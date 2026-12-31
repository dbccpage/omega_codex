import Gln.GaussianModel.Ramanujan.FormalSchemes.Completion.Chart
import Gln.GaussianModel.Ramanujan.FormalSchemes.Completion.RegularFunctions
import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Defs
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition

noncomputable section

namespace RamanujanBound.Formal.Example

open TopologicalSpace Filter Variety

variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective]

section
variable {I : Ideal X.A} [X.Homog I] {w : X.G ≃+ ℤ} {s : X.Form} {V : Opens (Pt I)} {f : Sec (opens I s)} (c : s.IsChart) (hf : f ∈ piece w _ 0)
include c hf

theorem exists_basic (N : ℕ) : ∃ (m : ℕ) (a : X.Form), a.deg = m • s.deg ∧ toSec _ s.val ^ m * f - toSec _ a.val ∈ fil _ N ∧
    ∀ x, x ∈ opens I (s * a) ↔ ∃ h : x ∈ opens I s, ev h f ≠ 0 := by
  obtain ⟨m, a, ha, e⟩ := exists_fraction (Ideal.le_radical c.mem_irr) le_rfl hf (N + 1)
  refine ⟨m, ⟨_, a, ha⟩, by simp, fil_anti N.le_succ e, fun x => ?_⟩
  rw [opens_mul, Opens.mem_inf, ← exists_prop]
  refine exists_congr fun h => value_ne_zero.symm.trans ?_
  rw [← ev_toSec h, ← ev_of_fil h e]
  simp [value_ne_zero.2 h]

theorem basic_fraction (l : V ≤ opens I s) (b : ∀ x, x ∈ V ↔ ∃ h : x ∈ opens I s, ev h f ≠ 0) {g : Sec V} (hg : g ∈ piece w V 0) (N : ℕ) :
    ∃ m : ℕ, ∃ a ∈ piece w _ 0, res l f ^ m * g - res l a ∈ I.map (toSec V) ^ N := by
  obtain ⟨m, a, d, e, b'⟩ := exists_basic c hf N
  obtain rfl : V = opens I (s * a) := SetLike.ext fun x => (b x).trans (b' x).symm
  obtain ⟨j, u, hu, z⟩ := exists_fraction (Ideal.le_radical (c.mul a).mem_irr) le_rfl hg N
  replace hu : u ∈ X.deg (((m + 1) * j) • s.deg) := by convert hu using 2; simp [d]; module
  let q := chart I s w (s.frac ((m + 1) * j) u)
  refine ⟨j, q, q.2, mem_pow_of_fil (c.mul a) (sub_mem (by simpa using SetLike.mul_mem_graded (SetLike.pow_mem_graded j (res_mem w l hf)) hg)
    (res_mem w l q.2)) ((Ideal.unit_mul_mem_iff_mem _ ((isUnit_toSec w l).pow ((m + 1) * j))).1 ?_)⟩
  have e := res_mem_fil l e
  have hq := congrArg (Ideal.Quotient.mk (fil _ N) ∘ res l) (chart_frac w hu)
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, res_toSec, sub_eq_zero, Form.val_mul, Function.comp] at e z hq ⊢
  rw [← e] at z
  linear_combination z - hq

theorem basic_kernel (l : V ≤ opens I s) (b : ∀ x, x ∈ V ↔ ∃ h : x ∈ opens I s, ev h f ≠ 0) {g} (hg : g ∈ piece w _ 0) {N : ℕ}
    (h : res l g ∈ I.map (toSec V) ^ N) : ∃ m : ℕ, f ^ m * g ∈ I.map (toSec _) ^ N := by
  obtain ⟨m, a, -, e, b'⟩ := exists_basic c hf N
  obtain rfl : V = opens I (s * a) := SetLike.ext fun x => (b x).trans (b' x).symm
  obtain ⟨i, u, -, z⟩ := exists_fraction (Ideal.le_radical c.mem_irr) le_rfl hg N
  obtain ⟨j, h⟩ := exists_pow_mul_mem (I := I) (a := u) (N := N) (Ideal.le_radical (c.mul a).mem_irr)
    (by simpa using sub_mem (Ideal.mul_mem_left _ (toSec _ s.val ^ i) (pow_le_fil h)) (res_mem_fil l z))
  refine ⟨j, mem_pow_of_fil c (SetLike.mul_mem_graded (SetLike.pow_mem_graded j hf) hg)
    ((Ideal.unit_mul_mem_iff_mem _ ((isUnit_toSec w (le_refl (opens I s))).pow ((m + 1) * j + i))).1 ?_)⟩
  have h := toSec_mem_fil (U := opens I s) h
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, sub_eq_zero, Form.val_mul] at e z h ⊢
  rw [← e, ← z] at h
  linear_combination h

end

variable (X) in
structure Data where
  w : X.G ≃+ ℤ
  polarises : X.Polarises (w.symm 1)
  (r c : ℕ)
  two_le : 2 ≤ r
  t : Fin c → X.Form
  pos (j : Fin c) : 0 < w (t j).deg
  I : Ideal X.A
  [homog : X.Homog I]
  span : I = .span (.range fun j => (t j).val)
  dim_eq : X.dim = r + c
  dim_le : ∀ x ∈ X.zeros I, x.dim ≤ r
  smooth : X.SmoothAlong I
  weakLef : X.WeakLefschetz₃ I

attribute [instance] Data.homog

namespace Data

variable (D : Data X) (p : ℕ)

omit [IsAlgClosed k] [X.Projective] in
theorem span_eq (U : Opens (Pt D.I)) : Ideal.span (.range fun j => toSec U (D.t j).val) = D.I.map (toSec U) := by
  rw [Set.range_comp' (toSec U), ← Ideal.map_span, ← D.span]

omit [IsAlgClosed k] [X.Projective] in
theorem exists_pos (x : X.Point) (s : X.Form) : ∃ v : X.Form, v.val ∉ x.ideal ∧ ∃ n : ℕ, 0 < n ∧ D.w (s * v).deg = n := by
  obtain ⟨n, ⟨v, m, h⟩, pos⟩ := ((D.polarises.ample x (-s.deg)).and (eventually_gt_atTop 0)).exists
  exact ⟨⟨_, v, m⟩, h, n, pos, by simp⟩

omit [IsAlgClosed k] [X.Projective] in
theorem polarises_of_pos {g : X.G} (h : 0 < D.w g) : X.Polarises g := by
  convert D.polarises.nsmul (n := (D.w g).toNat) (by omega) using 1
  exact D.w.injective (by simp [h.le])

theorem eq_opens {s : X.Form} {U : Opens (Pt D.I)} (b : (rings D.I D.w).IsBasic (toSec ⊤ s.val) U) : U = opens D.I s :=
  SetLike.ext fun x => (b x).trans (by simp [value_eq_zero s.mem])

def IsChart (U : Opens (Pt D.I)) : Prop := ∃ s : X.Form, U = opens D.I s ∧ s.IsChart ∧ ∃ B : X.PBasis p X.dim, B.s.val ∣ s.val

variable [Fact p.Prime] [CharP k p] [X.Integral]

theorem exists_pBasis (x : Pt D.I) : ∃ B : X.PBasis p X.dim, x ∈ opens D.I B.s ∧ B.s.IsChart := by
  obtain ⟨d, B, h⟩ := x.1.exists_pBasis (p := p) (D.smooth.regular _ x.2.1)
  obtain rfl := B.eq_dim h.1
  exact ⟨B, h⟩

abbrev space : Space k p where
  toRings := rings D.I D.w
  d := X.dim
  r := D.r
  c := D.c
  d_eq := D.dim_eq
  two_le := D.two_le
  connected := connected D.w D.weakLef
  IsChart := D.IsChart p
  weight j := (D.w (D.t j).deg).toNat
  weight_pos j := by simpa using D.pos j
  t U j := toSec U (D.t j).val
  t_mem j _ := by rw [Int.toNat_of_nonneg (D.pos j).le]; exact toSec_mem D.w (D.t j).mem
  t_res _ _ _ _ := by simp
  exists_unit := by rintro _ ⟨s, rfl, c, -⟩; exact exists_units D.I D.w c 1
  noetherian := by rintro _ ⟨s, rfl, c, -⟩; exact (isCompletion D.I D.w c).noetherian
  complete := by rintro _ ⟨s, rfl, c, -⟩; rw [D.span_eq]; have := (isCompletion D.I D.w c).complete; rwa [← ideal₀_eq D.w c] at this
  exists_basis := by rintro _ ⟨s, rfl, c, B, h⟩; exact (exists_basis D.I D.w c B h).elim fun _ h => ⟨_, h⟩
  finiteType := by rintro _ ⟨s, rfl, c, -⟩; rw [D.span_eq]; exact finiteType D.w c
  exists_point := by rintro _ φ ⟨s, rfl, c, -⟩; rw [D.span_eq]; exact exists_point D.w c φ
  exists_basic := by
    rintro _ f ⟨s, rfl, c, B, h⟩ hf
    obtain ⟨-, a, -, -, b⟩ := exists_basic c hf 0
    exact ⟨_, ⟨_, rfl, c.mul a, B, h.mul_right _⟩, b⟩
  exists_function := by
    rintro _ V x h ⟨s, rfl, c, -⟩ m
    obtain ⟨t, -, ht, l⟩ := exists_opens (V.2.eventually_mem m)
    obtain ⟨u, hu, unit⟩ := exists_units D.I D.w c (-D.w t.deg)
    exact ⟨u * toSec _ t.val, by simpa using SetLike.mul_mem_graded hu (toSec_mem D.w t.mem),
      by simp [value_ne_zero.2 ht, (unit.map (ev h)).ne_zero], fun y h n => l y (value_ne_zero.1 fun z => n (by simp [z]))⟩
  fraction := by rintro _ V l f g N ⟨s, rfl, c, -⟩ hf b hg; rw [D.span_eq]; exact basic_fraction c hf l b hg N
  kernel := by rintro _ V l f g N ⟨s, rfl, c, -⟩ hf b hg; rw [D.span_eq, D.span_eq]; exact basic_kernel c hf l b hg
  ample {U x} m := by
    obtain ⟨t, -, ht, l⟩ := exists_opens (U.2.eventually_mem m)
    obtain ⟨B, hB, c⟩ := D.exists_pBasis p x
    obtain ⟨v, hv, n, pos, e⟩ := D.exists_pos x.1 (B.s * t)
    exact ⟨n, pos, _, regular_value D.w (B.s * t * v).mem e, opens D.I (B.s * t * v), by rw [opens_mul, opens_mul]; exact fun y h => l y h.1.2,
      ⟨_, rfl, (c.mul t).mul v, B, (dvd_mul_right ..).mul_right _⟩, x.1.isPrime.mul_notMem (x.1.isPrime.mul_notMem hB ht) hv, fun _ => value_ne_zero.symm⟩
  finite := by
    obtain ⟨e, n, s, hs, h⟩ := (D.polarises.ample.dim_lt_iff (isClosed_zeros D.I)).1 fun x z => Nat.lt_succ_of_le (D.dim_le x z)
    exact ⟨e, n.bot_lt, _, fun i => regular_value D.w (hs i) (by simp), fun m pos b =>
      integral D.polarises n.bot_lt hs (fun x => (h x.1 x.2.1).imp fun i => (value_eq_zero (hs i)).not.2) pos⟩
  proper := proper D.polarises

def model [IsDomain X.A] : (D.space p).GoodModel where
  X := X
  weight := D.w
  weight_injective := D.w.injective
  polarises := D.polarises_of_pos
  exists_pos := ⟨D.w.symm 1, by simp⟩
  ring := toSec ⊤
  ring_injective := (injective_iff_map_eq_zero _).2 fun a z => by
    obtain ⟨x⟩ := (connected D.w D.weakLef).toNonempty
    obtain ⟨s, hs, e⟩ := Mod.near_of_forall (N := X.O) (S := ⊥) (m := a) x.2.1 fun n => by
      simpa using algebraMap_mem_small.1 (mem_fil.1 (show toSec ⊤ a ∈ fil ⊤ n from z ▸ zero_mem _) x trivial)
    exact (mul_eq_zero.1 e).resolve_left fun z => hs (z ▸ zero_mem _)
  ring_mem := toSec_mem D.w
  pt := Subtype.val
  mem_pt s x := by simp [value_eq_zero s.mem]
  I := D.I
  isEmbedding := .subtypeVal
  range_pt := Subtype.range_coe_subtype
  map_ideal {U} _ := (D.span_eq U).symm
  fraction := by
    rintro _ t g f N ⟨s, rfl, c, -⟩ pos b hf
    obtain ⟨m, a, ha, e⟩ := exists_fraction ((D.polarises_of_pos pos).mem_radical t.mem) (D.eq_opens b).ge hf N
    replace ha : a ∈ X.deg (g + m • t.deg) := by simpa using ha
    rw [Space.ideal, D.span_eq]
    exact ⟨m, a, ha, mem_pow_of_fil c (sub_mem (SetLike.mul_mem_graded (SetLike.pow_mem_graded m (toSec_mem D.w t.mem)) hf)
      (by simpa [add_comm] using toSec_mem (U := opens D.I s) D.w ha)) e⟩
  kernel {U s a} N _ pos b h := by
    obtain rfl := D.eq_opens b
    rw [Space.ideal, D.span_eq] at h
    exact exists_pow_mul_mem ((D.polarises_of_pos pos).mem_radical s.mem) (pow_le_fil h)
  smooth := D.smooth
  dim_eq := rfl
  weakLef := D.weakLef

end Data

end RamanujanBound.Formal.Example
