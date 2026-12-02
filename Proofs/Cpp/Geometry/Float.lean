import Proofs.Cpp.Geometry.Polygon
import Proofs.Cpp.Lib.LongDouble

/-! # Geometry on `long double` (`T = long double`): rounding error bounds

`LD` is `long double` (`Proofs/Cpp/Lib/LongDouble.lean`: each `+ - * /` rounds to 64 significant bits). For each
function the computed `long double` values *track* the exact rational results of the same formulas on the same input
values (`Tracks a x`: `|a - x.val| ≤ x.err`, the bound propagated through the expression, `AV`), and each decision
through `sign` (tolerance `EPS`) is the exact one when the exact value is farther than the error bound from `±EPS`. -/

open Std.Do Proofs.Cpp Proofs.Cpp.Gen Proofs.Cpp.Vector Proofs.Cpp.Line Proofs.Cpp.Polygon

namespace Proofs.Cpp.GeometryFloat

/-- The exact rational values of `long double` points and lines. -/
def toQ (a : cp.Vec2 LD) : cp.Vec2 Rat := ⟨a.x.v, a.y.v⟩
def toLQ (l : cp.Line LD) : cp.Line Rat := ⟨toQ l.p, toQ l.q⟩

def ex (a : LD) : AV := AV.ex a.v

/-! ## Decisions through `sign` -/

theorem signVal_ld (x : LD) : signVal x = signVal x.v := rfl

/-- A computed value within `δ` of `c` has the sign of `c` (with the tolerance `EPS`) when `c` is farther than `δ`
from `±EPS`. -/
theorem signVal_of_approx (x : LD) (c δ : Rat) (h : Approx x.v c δ) (h1 : δ < |c - cp.EPS|) (h2 : δ < |c + cp.EPS|) :
    signVal x = signVal c := by
  rw [signVal_ld]
  unfold signVal Approx at *
  simp only [Cpp.ToReal.toReal, id] at *
  have hd0 : 0 ≤ δ := le_trans (abs_nonneg _) h
  have he0 := eps_bounds.1
  rw [abs_le] at h
  obtain ⟨hl, hr⟩ := h
  rcases lt_or_ge cp.EPS c with hc | hc
  · rw [abs_of_pos (by linarith)] at h1
    rw [if_pos (by linarith), if_pos hc]
  · rcases lt_or_ge c (-cp.EPS) with hc' | hc'
    · rw [abs_of_neg (by linarith)] at h2
      rw [if_neg (by linarith), if_pos (by linarith), if_neg (by linarith), if_pos hc']
    · have hc1 : c < cp.EPS := lt_of_le_of_ne hc (by intro e; rw [e, sub_self, abs_zero] at h1; linarith)
      have hc2 : -cp.EPS < c := lt_of_le_of_ne hc' (by intro e; rw [← e, neg_add_cancel, abs_zero] at h2; linarith)
      rw [abs_of_neg (by linarith : c - cp.EPS < 0)] at h1
      rw [abs_of_pos (by linarith : 0 < c + cp.EPS)] at h2
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_lt.2 hc), if_neg (not_lt.2 hc')]

/-! ## `Vec2<long double>` -/

def crossAV (a b : cp.Vec2 LD) : AV := ((ex a.x).mul (ex b.y)).sub ((ex a.y).mul (ex b.x))

theorem cross_tracks (a b : cp.Vec2 LD) : Tracks (a.x * b.y - a.y * b.x) (crossAV a b) :=
  ((Tracks.leaf _).mul (Tracks.leaf _)).sub ((Tracks.leaf _).mul (Tracks.leaf _))

theorem crossAV_val (a b : cp.Vec2 LD) : (crossAV a b).val = (toQ a).x * (toQ b).y - (toQ a).y * (toQ b).x := rfl

/-- The error of `cross` is at most `3 · 2^-64 (|a.x b.y| + |a.y b.x|)`. -/
theorem crossAV_err (a b : cp.Vec2 LD) :
    (crossAV a b).err ≤ 3 * uLD * (|a.x.v * b.y.v| + |a.y.v * b.x.v|) := by
  have hu := uLD_nonneg
  have hu1 : uLD ≤ 1 := by unfold uLD uP; norm_num
  simp only [crossAV, ex, AV.ex, AV.mul, AV.sub, eMul, eSub, mul_zero, add_zero, zero_add]
  have hd : |a.x.v * b.y.v - a.y.v * b.x.v| ≤ |a.x.v * b.y.v| + |a.y.v * b.x.v| := abs_sub _ _
  have hP := abs_nonneg (a.x.v * b.y.v)
  have hQ := abs_nonneg (a.y.v * b.x.v)
  nlinarith [mul_le_mul_of_nonneg_left hd hu, mul_nonneg hu hP, mul_nonneg hu hQ,
    mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu (add_nonneg hP hQ))]

/-- `compare_arg` on `long double` points decides as on their exact values when the cross product is decided
exactly (it is farther than its error bound from `±EPS`). -/
theorem argLt_ld (a b : cp.Vec2 LD)
    (h1 : (crossAV a b).err < |(crossAV a b).val - cp.EPS|) (h2 : (crossAV a b).err < |(crossAV a b).val + cp.EPS|) :
    argLt a b = argLt (toQ a) (toQ b) := by
  unfold argLt
  have hz : ∀ c : cp.Vec2 LD, zone c = zone (toQ c) := fun _ => rfl
  rw [hz a, hz b, signVal_of_approx _ _ _ (cross_tracks a b) h1 h2]
  rfl

def diffAV (x y : LD) : AV := (ex x).sub (ex y)

theorem diff_tracks (x y : LD) : Tracks (x - y) (diffAV x y) := (Tracks.leaf _).sub (Tracks.leaf _)

theorem diffAV_err (x y : LD) : (diffAV x y).err = uLD * |x.v - y.v| := by
  simp [diffAV, ex, AV.ex, AV.sub, eSub]

/-- `==` on `long double` points decides as on their exact values when both coordinate differences are farther
than `2^-64 |difference|` from `±EPS`. -/
theorem eqVal_ld (a b : cp.Vec2 LD)
    (hx1 : (diffAV a.x b.x).err < |a.x.v - b.x.v - cp.EPS|) (hx2 : (diffAV a.x b.x).err < |a.x.v - b.x.v + cp.EPS|)
    (hy1 : (diffAV a.y b.y).err < |a.y.v - b.y.v - cp.EPS|) (hy2 : (diffAV a.y b.y).err < |a.y.v - b.y.v + cp.EPS|) :
    eqVal a b = eqVal (toQ a) (toQ b) := by
  unfold eqVal
  rw [signVal_of_approx _ _ _ (diff_tracks a.x b.x) hx1 hx2, signVal_of_approx _ _ _ (diff_tracks a.y b.y) hy1 hy2]
  rfl

/-- `compare_x` on `long double` points decides as on their exact values under the margin of the x difference. -/
theorem xLt_ld (a b : cp.Vec2 LD)
    (h1 : (diffAV a.x b.x).err < |a.x.v - b.x.v - cp.EPS|) (h2 : (diffAV a.x b.x).err < |a.x.v - b.x.v + cp.EPS|) :
    xLt a b = xLt (toQ a) (toQ b) := by
  unfold xLt
  rw [signVal_of_approx _ _ _ (diff_tracks a.x b.x) h1 h2]
  rfl

/-- The arithmetic operators: each coordinate within its propagated bound of the exact value. -/
theorem op_add_tracks (a b : cp.Vec2 LD) :
    Tracks (a.x + b.x) ((ex a.x).add (ex b.x)) ∧ Tracks (a.y + b.y) ((ex a.y).add (ex b.y)) :=
  ⟨(Tracks.leaf _).add (Tracks.leaf _), (Tracks.leaf _).add (Tracks.leaf _)⟩

theorem op_sub_tracks (a b : cp.Vec2 LD) :
    Tracks (a.x - b.x) ((ex a.x).sub (ex b.x)) ∧ Tracks (a.y - b.y) ((ex a.y).sub (ex b.y)) :=
  ⟨(Tracks.leaf _).sub (Tracks.leaf _), (Tracks.leaf _).sub (Tracks.leaf _)⟩

theorem op_mul_T_tracks (a : cp.Vec2 LD) (c : LD) :
    Tracks (a.x * c) ((ex a.x).mul (ex c)) ∧ Tracks (a.y * c) ((ex a.y).mul (ex c)) :=
  ⟨(Tracks.leaf _).mul (Tracks.leaf _), (Tracks.leaf _).mul (Tracks.leaf _)⟩

theorem op_div_T_tracks (a : cp.Vec2 LD) (c : LD) (hc : c.v ≠ 0) :
    Tracks (a.x / c) ((ex a.x).div (ex c)) ∧ Tracks (a.y / c) ((ex a.y).div (ex c)) := by
  have : (ex c).err < |(ex c).val| := by simp [ex, AV.ex]; exact hc
  exact ⟨(Tracks.leaf _).div (Tracks.leaf _) this, (Tracks.leaf _).div (Tracks.leaf _) this⟩

theorem op_mul_Vec2_tracks (a b : cp.Vec2 LD) :
    Tracks (a.x * b.x - a.y * b.y) (((ex a.x).mul (ex b.x)).sub ((ex a.y).mul (ex b.y))) ∧
    Tracks (a.x * b.y + a.y * b.x) (((ex a.x).mul (ex b.y)).add ((ex a.y).mul (ex b.x))) :=
  ⟨((Tracks.leaf _).mul (Tracks.leaf _)).sub ((Tracks.leaf _).mul (Tracks.leaf _)),
   ((Tracks.leaf _).mul (Tracks.leaf _)).add ((Tracks.leaf _).mul (Tracks.leaf _))⟩

/-- The squared norm of the divisor in `a / b` (complex quotient). -/
def normAV (b : cp.Vec2 LD) : AV := ((ex b.x).mul (ex b.x)).add ((ex b.y).mul (ex b.y))

theorem op_div_Vec2_tracks (a b : cp.Vec2 LD) (hn : (normAV b).err < |(normAV b).val|) :
    Tracks ((a.x * b.x + a.y * b.y) / (b.x * b.x + b.y * b.y))
      ((((ex a.x).mul (ex b.x)).add ((ex a.y).mul (ex b.y))).div (normAV b)) ∧
    Tracks ((a.y * b.x - a.x * b.y) / (b.x * b.x + b.y * b.y))
      ((((ex a.y).mul (ex b.x)).sub ((ex a.x).mul (ex b.y))).div (normAV b)) := by
  have hN : Tracks (b.x * b.x + b.y * b.y) (normAV b) :=
    ((Tracks.leaf _).mul (Tracks.leaf _)).add ((Tracks.leaf _).mul (Tracks.leaf _))
  exact ⟨(((Tracks.leaf _).mul (Tracks.leaf _)).add ((Tracks.leaf _).mul (Tracks.leaf _))).div hN hn,
    (((Tracks.leaf _).mul (Tracks.leaf _)).sub ((Tracks.leaf _).mul (Tracks.leaf _))).div hN hn⟩

/-! ## `Line<long double>` -/

def dirAV (l m : cp.Line LD) : AV :=
  (((ex l.q.x).sub (ex l.p.x)).mul ((ex m.q.y).sub (ex m.p.y))).sub
    (((ex l.q.y).sub (ex l.p.y)).mul ((ex m.q.x).sub (ex m.p.x)))

theorem dir_tracks (l m : cp.Line LD) : Tracks (dirCrossT l m) (dirAV l m) :=
  (((Tracks.leaf _).sub (Tracks.leaf _)).mul ((Tracks.leaf _).sub (Tracks.leaf _))).sub
    (((Tracks.leaf _).sub (Tracks.leaf _)).mul ((Tracks.leaf _).sub (Tracks.leaf _)))

theorem dirAV_val (l m : cp.Line LD) : (dirAV l m).val = dirCross (toLQ l) (toLQ m) := rfl

/-- The parallel test of the intersections is the exact one under the margin of the direction cross product. -/
theorem parallel_ld (l m : cp.Line LD) (h1 : (dirAV l m).err < |(dirAV l m).val - cp.EPS|)
    (h2 : (dirAV l m).err < |(dirAV l m).val + cp.EPS|) :
    signVal (dirCrossT l m) = signVal (dirCross (toLQ l) (toLQ m)) :=
  signVal_of_approx _ _ _ (dir_tracks l m) h1 h2

/-- The tracked parameters `(s, u)` and the divisor `g` of `vector_intersection`. -/
def paramsAV (l m : cp.Line LD) : AV × AV × AV :=
  let a := (ex l.q.x).sub (ex l.p.x)
  let b := ((ex m.q.x).sub (ex m.p.x)).neg
  let c := (ex l.q.y).sub (ex l.p.y)
  let d := ((ex m.q.y).sub (ex m.p.y)).neg
  let e := (ex m.p.x).sub (ex l.p.x)
  let f := (ex m.p.y).sub (ex l.p.y)
  let g := (a.mul d).sub (b.mul c)
  (((d.mul e).sub (b.mul f)).div g, ((a.mul f).sub (c.mul e)).div g, g)

theorem paramsAV_val (l m : cp.Line LD) :
    (paramsAV l m).1.val = (params (toLQ l) (toLQ m)).1 ∧ (paramsAV l m).2.1.val = (params (toLQ l) (toLQ m)).2 := ⟨rfl, rfl⟩

/-- The parameters of `vector_intersection` on `long double` track the exact ones when the computed divisor's error
is below its exact value. -/
theorem params_tracks (l m : cp.Line LD) (hg : (paramsAV l m).2.2.err < |(paramsAV l m).2.2.val|) :
    Tracks (paramsT l m).1 (paramsAV l m).1 ∧ Tracks (paramsT l m).2 (paramsAV l m).2.1 := by
  have ha := (Tracks.leaf l.q.x).sub (Tracks.leaf l.p.x)
  have hb := ((Tracks.leaf m.q.x).sub (Tracks.leaf m.p.x)).neg
  have hc := (Tracks.leaf l.q.y).sub (Tracks.leaf l.p.y)
  have hd := ((Tracks.leaf m.q.y).sub (Tracks.leaf m.p.y)).neg
  have he := (Tracks.leaf m.p.x).sub (Tracks.leaf l.p.x)
  have hf := (Tracks.leaf m.p.y).sub (Tracks.leaf l.p.y)
  have hG := (ha.mul hd).sub (hb.mul hc)
  exact ⟨(((hd.mul he).sub (hb.mul hf)).div hG hg), (((ha.mul hf).sub (hc.mul he)).div hG hg)⟩

/-- The intersection point `l.p + (l.q - l.p) s` of `line_intersection` / `segment_intersection`. -/
def meetAV (l m : cp.Line LD) : AV × AV :=
  ((ex l.p.x).add (((ex l.q.x).sub (ex l.p.x)).mul (paramsAV l m).1),
   (ex l.p.y).add (((ex l.q.y).sub (ex l.p.y)).mul (paramsAV l m).1))

theorem meet_tracks (l m : cp.Line LD) (hg : (paramsAV l m).2.2.err < |(paramsAV l m).2.2.val|) :
    Tracks (meetT l m).x (meetAV l m).1 ∧ Tracks (meetT l m).y (meetAV l m).2 := by
  have hs := (params_tracks l m hg).1
  exact ⟨(Tracks.leaf _).add (((Tracks.leaf _).sub (Tracks.leaf _)).mul hs),
    (Tracks.leaf _).add (((Tracks.leaf _).sub (Tracks.leaf _)).mul hs)⟩

theorem meetAV_val (l m : cp.Line LD) :
    (meetAV l m).1.val = (meet (toLQ l) (toLQ m)).x ∧ (meetAV l m).2.val = (meet (toLQ l) (toLQ m)).y := ⟨rfl, rfl⟩

/-- `find_point`: the slope's divisor bounded away from 0 by its error. -/
def lineYAV (l : cp.Line LD) (x : LD) : AV :=
  let k := ((ex l.q.y).sub (ex l.p.y)).div ((ex l.q.x).sub (ex l.p.x))
  (k.mul (ex x)).add ((ex l.p.y).sub (k.mul (ex l.p.x)))

theorem lineY_tracks (l : cp.Line LD) (x : LD)
    (hd : ((ex l.q.x).sub (ex l.p.x)).err < |((ex l.q.x).sub (ex l.p.x)).val|) :
    Tracks (lineYT l x) (lineYAV l x) := by
  have hk := ((Tracks.leaf l.q.y).sub (Tracks.leaf l.p.y)).div ((Tracks.leaf l.q.x).sub (Tracks.leaf l.p.x)) hd
  exact (hk.mul (Tracks.leaf x)).add ((Tracks.leaf _).sub (hk.mul (Tracks.leaf _)))

theorem lineYAV_val (l : cp.Line LD) (x : LD) : (lineYAV l x).val = lineY (toLQ l) x.v := rfl

/-! ## `area` on `long double` -/

/-- The tracked `i`-th term `(y_{i+1} + y_i)(x_{i+1} - x_i)`. -/
def termAV (s : Array (cp.Vec2 LD)) (i : Nat) : AV :=
  ((ex s[nxt s.size i]!.y).add (ex s[i]!.y)).mul ((ex s[nxt s.size i]!.x).sub (ex s[i]!.x))

theorem term_tracks (s : Array (cp.Vec2 LD)) (i : Nat) : Approx (areaTerm s i) (termAV s i).val (termAV s i).err :=
  ((Tracks.leaf _).add (Tracks.leaf _)).mul ((Tracks.leaf _).sub (Tracks.leaf _))

/-- The exact shoelace terms of the exact vertices. -/
theorem termAV_val (s : Array (cp.Vec2 LD)) (i : Nat) :
    (termAV s i).val = (s[nxt s.size i]!.y.v + s[i]!.y.v) * (s[nxt s.size i]!.x.v - s[i]!.x.v) := rfl

/-- `area` on `long double` vertices: the computed value is within `Σ err_i + ((1 + 2^-64)^(n+1) - 1) · ½ Σ |t_i|` of
the exact `-½ Σ (y_{i+1} + y_i)(x_{i+1} - x_i)` (the shoelace area), where `t_i` are the computed terms and `err_i`
their bounds. -/
theorem area_ld_err (s : Array (cp.Vec2 LD)) :
    |roundLD (-(areaAcc s s.size) / 2) - (-(∑ i ∈ Finset.range s.size, (termAV s i).val) / 2)| ≤
      ((1 + 1 / 2 ^ 64) ^ (s.size + 1) - 1) * ((∑ i ∈ Finset.range s.size, |areaTerm s i|) / 2) +
        (∑ i ∈ Finset.range s.size, (termAV s i).err) / 2 := by
  have h1 := area_err s
  have h2 : |areaSum s - ∑ i ∈ Finset.range s.size, (termAV s i).val| ≤ ∑ i ∈ Finset.range s.size, (termAV s i).err := by
    unfold areaSum
    rw [← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => term_tracks s i))
  calc _ = |(roundLD (-(areaAcc s s.size) / 2) - (-(areaSum s) / 2)) +
          (∑ i ∈ Finset.range s.size, (termAV s i).val - areaSum s) / 2| := by ring_nf
    _ ≤ |roundLD (-(areaAcc s s.size) / 2) - (-(areaSum s) / 2)| +
          |(∑ i ∈ Finset.range s.size, (termAV s i).val - areaSum s) / 2| := abs_add_le _ _
    _ ≤ _ := by
        gcongr
        rw [abs_div, abs_sub_comm, abs_of_pos (by norm_num : (0 : Rat) < 2)]
        exact div_le_div_of_nonneg_right h2 (by norm_num)

/-! ## `in_polygon` on `long double` -/

/-- The margins under which edge `i` is decided exactly: its x difference against `±EPS`, and for a non-vertical
edge the slope's divisor and the height of the edge above `p.x` against `p.y`. -/
def EdgeMargin (p : cp.Vec2 LD) (poly : Array (cp.Vec2 LD)) (i : Nat) : Prop :=
  let a := poly[i]!
  let b := poly[nxt poly.size i]!
  (diffAV a.x b.x).err < |a.x.v - b.x.v - cp.EPS| ∧ (diffAV a.x b.x).err < |a.x.v - b.x.v + cp.EPS| ∧
    (signVal (a.x.v - b.x.v) ≠ 0 →
      ((ex b.x).sub (ex a.x)).err < |((ex b.x).sub (ex a.x)).val| ∧
      (lineYAV ⟨a, b⟩ p.x).err < |(lineYAV ⟨a, b⟩ p.x).val - p.y.v|)

theorem map_get (poly : Array (cp.Vec2 LD)) (i : Nat) (hi : i < poly.size) :
    (poly.map toQ)[i]! = toQ poly[i]! := by
  rw [getElem!_pos (poly.map toQ) i (by simpa using hi), Array.getElem_map, getElem!_pos poly i hi]

theorem nxt_lt (n i : Nat) (hi : i < n) : nxt n i < n := by unfold nxt; split_ifs <;> omega

/-- A computed value farther than its error from `y` is on the same side of `y` as the exact value. -/
theorem lt_iff_of_approx {a : LD} {x : AV} {y : Rat} (h : Tracks a x) (hm : x.err < |x.val - y|) :
    a.v < y ↔ x.val < y := by
  unfold Tracks Approx at h
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro ha
    by_contra hc
    rw [abs_of_nonneg (by linarith)] at hm
    linarith
  · intro hx
    rw [abs_of_neg (by linarith)] at hm
    linarith

/-- Under its margins, edge `i` crosses the ray from `p` exactly when it does for the exact values. -/
theorem crosses_ld (p : cp.Vec2 LD) (poly : Array (cp.Vec2 LD)) (i : Nat) (hi : i < poly.size)
    (hm : EdgeMargin p poly i) : crossesT p poly i ↔ crosses (toQ p) (poly.map toQ) i := by
  unfold EdgeMargin at hm
  obtain ⟨m1, m2, m3⟩ := hm
  unfold crossesT crosses
  simp only [Array.size_map]
  rw [map_get poly i hi, map_get poly _ (nxt_lt _ _ hi)]
  set a := poly[i]!
  set b := poly[nxt poly.size i]!
  rw [signVal_of_approx _ _ _ (diff_tracks a.x b.x) m1 m2]
  simp only [toQ, LD.toReal_v, Cpp.ToReal.toReal, id]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨d1, d2⟩ := m3 h1
    have ht := lineY_tracks ⟨a, b⟩ p.x d1
    rw [lineYAV_val] at d2
    exact ⟨h1, h2, (lt_iff_of_approx ht d2).1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨d1, d2⟩ := m3 h1
    have ht := lineY_tracks ⟨a, b⟩ p.x d1
    rw [lineYAV_val] at d2
    exact ⟨h1, h2, (lt_iff_of_approx ht d2).2 h3⟩

/-- `in_polygon` on `long double` returns the even-odd answer of the exact values when every edge has its margins. -/
theorem crossCount_ld (p : cp.Vec2 LD) (poly : Array (cp.Vec2 LD))
    (hm : ∀ i < poly.size, EdgeMargin p poly i) :
    crossCountT p poly poly.size = crossCount (toQ p) (poly.map toQ) poly.size := by
  unfold crossCountT crossCount
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact crosses_ld p poly i (Finset.mem_range.1 hi) (hm i (Finset.mem_range.1 hi))

end Proofs.Cpp.GeometryFloat
