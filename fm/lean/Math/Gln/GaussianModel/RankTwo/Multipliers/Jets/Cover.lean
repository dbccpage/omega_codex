import Gln.GaussianModel.RankTwo.BaseChange.Defs
import Gln.GaussianModel.MaassForms.Variety.Hull.Main
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Jets.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ι κ : Type} [Finite ι] [Finite κ] {N B : Ω.Sub Unit} {C A A' : Ω.Sub ι} {S : Set Site} {Λ : ℝ}

def defect (k : SubField Ω) (Λ : ℝ) (N B : Ω.Sub Unit) (C A : Ω.Sub ι) : ℝ := rawHull k Λ (C ⊓ N.pow ι) (A ⊔ B.pow ι) - exc C A * rawHull k Λ N B

structure Off (k : SubField Ω) (S : Set Site) (Λ : ℝ) (N B : Ω.Sub Unit) : Prop where
  rich : k.Rich
  nonneg : 0 ≤ Λ
  const : k N
  source : On Sᶜ N
  kernel : On Sᶜ B

theorem rawHull_le_of_op {N' A' : Ω.Sub κ} (l : 0 ≤ Λ) (g : Ω.Sub ι → Ω.Sub κ) (c : ∀ K, k K → k (g K)) (e : ∀ X Y, exc (g X) (g Y) ≤ exc X Y)
    (n : N' ≤ g C) (a : g A ≤ A') : rawHull k Λ N' A' ≤ rawHull k Λ C A :=
  (unnormalisedHull_mono l le_rfl n a).trans <| le_rawHull fun K h => (rawHull_le l (c K h)).trans (by grw [e, e])

namespace Off
variable (h : Off k S Λ N B)
include h

theorem map_eq (a : On S A) (f : Mat κ ι) : defect k Λ N B (.map f ⊤) A = defect k Λ N B ⊤ (A.comap f) := by
  obtain ⟨-, l, -, n, b⟩ := h
  rw [defect, defect, ← map_inf_pow (by sites), ← comap_sup_pow (by sites), excess_of_ge₂ le_top, GaussianFoundations.rk_comap, rk_top, sub_sub_cancel]
  congr 1
  exact (rawHull_le_of_op l (·.map f) (fun _ => k.map) (excess_map_le₃ f) le_rfl (map_le_iff.2 le_rfl)).antisymm
    (rawHull_le_of_op l (·.comap f) (fun _ => k.comap) (excess_comap_le₄ f) (map_le_iff.1 le_rfl) le_rfl)

variable [Complete Ω]

theorem product (kc : k C) (c : On S C) (a : On S A) : exc (C ⊓ N.pow ι) (A ⊔ B.pow ι) = exc C A * exc N B ∧ 0 ≤ defect k Λ N B C A := by
  obtain ⟨r, l, kn, n, b⟩ := h
  obtain e | e := isEmpty_or_nonempty ι
  · have z (X Y : Ω.Sub ι) : exc X Y = 0 := excess_eq_zero₂.2 fun y _ => Subsingleton.elim 0 y ▸ zero_mem Y
    simpa [defect, z] using unnormalisedHull_nonneg l
  have p : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  obtain ⟨U, u, ⟨uN, uB⟩, uC, uA⟩ := Site.exists_large (((eventually_on N).and (eventually_on B)).and ((eventually_on C).and (eventually_on A)))
  have key (Z : Ω.Sub ι) (z : k Z) : exc (C ⊓ N.pow ι) (A ⊔ B.pow ι) = exc C A * exc N B ∧
      exc C A * rawHull k Λ N B ≤ exc (C ⊓ N.pow ι) Z + Λ * exc Z (A ⊔ B.pow ι) := by
    obtain ⟨W, w, wZ⟩ := exists_on Z
    obtain ⟨Φ, φ, m, o⟩ := r.ample.exists_packing ι (u.union w)
    have c' : On (Sᶜ ∩ U)ᶜ (pack Φ C) := Class.pack _ (by sites) (by sites)
    have a' : On (Sᶜ ∩ U)ᶜ (pack Φ A) := Class.pack _ (by sites) (by sites)
    have x := (le_unnormalisedHull_inf_sup r l kn (k.toClass.pack m kc) (On.inter n uN) (On.inter b uB) c' a').trans (rawHull_le l (k.toClass.pack m z))
    have y := excess_inf_sup_of_on_compl₂ (On.inter n uN) (On.inter b uB) c' a'
    have e₁ : N ⊓ pack Φ C = pack Φ (C ⊓ N.pow ι) := by rw [φ.packs.pack_inf_pow (by sites), pow_unit, inf_comm]
    have e₂ : B ⊔ pack Φ A = pack Φ (A ⊔ B.pow ι) := by
      rw [φ.packs.pack_sup (Indep.base (by sites)) (Indep.base (by sites)), φ.packs.pack_pow (by sites), pow_unit, sup_comm]
    rw [e₁, e₂, φ.excess_pack_eq_div_card (by sites) (by sites), φ.excess_pack_eq_div_card (by sites) (by sites)] at x y
    rw [φ.excess_pack_eq_div_card (by sites) (by sites)] at x
    field_simp at x y
    constructor <;> linarith
  exact ⟨(key ⊤ k.top).1, sub_nonneg.2 (le_rawHull fun Z z => (key Z z).2)⟩

theorem inf_sup (a : On S A) (a' : On S A') : defect k Λ N B ⊤ (A ⊓ A') ≤ defect k Λ N B ⊤ A + defect k Λ N B ⊤ A' ∧
    defect k Λ N B ⊤ (A ⊔ A') ≤ defect k Λ N B ⊤ A + defect k Λ N B ⊤ A' := by
  have b := h.kernel
  have p := (h.product (A := A ⊓ A') k.top (by sites) (by sites)).2
  have q := (h.product (A := A ⊔ A') k.top (by sites) (by sites)).2
  have := unnormalisedHull_submodular (k := k) h.nonneg (⊤ ⊓ N.pow ι) (A ⊔ B.pow ι) (⊤ ⊓ N.pow ι) (A' ⊔ B.pow ι)
  rw [sup_idem, inf_idem, ← sup_sup_distrib_right, ← inf_sup_pow (by sites) (by sites)] at this
  simp only [defect, excess_of_ge₂ le_top] at p q ⊢
  exact ⟨by linear_combination this + q + rawHull k Λ N B * rk_sup_add_inf A A', by linear_combination this + p + rawHull k Λ N B * rk_sup_add_inf A A'⟩

theorem sub_le (kc : k C) (c : On S C) (a : On S A) : defect k Λ N B C A ≤ defect k Λ N B ⊤ A := by
  have p := (h.product (A := A ⊔ C) k.top (by sites) (by sites)).2
  have := unnormalisedHull_inf_add_quot kc h.nonneg (N.pow ι) (A ⊔ B.pow ι)
  rw [inf_comm, sup_right_comm] at this
  simp only [defect, exc_sup_eq_sub_of_le le_top, top_inf_eq] at p ⊢
  linarith

theorem le_sub (kc : k C) (c : On S C) (a : On S A) (le : A ≤ C) : defect k Λ N B ⊤ A ≤ defect k Λ N B C A := by
  obtain ⟨r, l, kn, n, b⟩ := h
  have m := isMinimiser kn l B
  have o := on_minimiser (k := k) l n b
  generalize minimiser k Λ N B = K at m o
  have h : Off k S Λ K B := ⟨r, l, m.mem, o, b⟩
  have e₁ := (h.product kc c a).2
  have e₂ := unnormalisedHull_le_mul (A := A ⊔ B.pow ι) (k.inf k.top (Class.pow _ m.mem)) l
  have e₃ := unnormalisedHull_submodular (k := k) l (C ⊓ N.pow ι) (A ⊔ B.pow ι) (K.pow ι) (A ⊔ B.pow ι)
  have e₄ := rawHull_le_add_excess (k := k) l (⊤ ⊓ N.pow ι) (C ⊓ N.pow ι ⊔ K.pow ι) (A ⊔ B.pow ι)
  have e₅ := exc_pow_sup_inf_pow (X := ⊤) (X' := C) (by sites) (by sites) (by sites) (by sites) m.le
  have i : K.pow ι ≤ N.pow ι := by gcongr; exact m.le
  rw [(h.product k.top (by sites) a).1] at e₂
  rw [sup_idem, inf_idem, inf_assoc, inf_of_le_right i] at e₃
  rw [top_inf_eq, sup_of_le_right i, sup_comm] at e₅
  simp only [defect, top_inf_eq, e₅, m.unnormalisedHull_self l le_rfl le_rfl, m.eq, excess_of_ge₂ m.le, excess_of_ge₂ le, excess_of_ge₂ (le_top (α := Ω.Sub ι))] at e₁ e₂ e₄ ⊢
  linarith

theorem near (a : On S A) (a' : On S A') : defect k Λ N B ⊤ A ≤ defect k Λ N B ⊤ A' + dist A A' * (Λ * exc N B) := by
  have l := h.nonneg
  have := mul_exc_sub_unnormalisedHull_anti (A := A ⊔ B.pow ι) (A' := (A ⊔ A') ⊔ B.pow ι) (k.inf k.top (Class.pow _ h.const)) l (by gcongr; exact le_sup_left)
  rw [(h.product k.top (by sites) a).1, (h.product k.top (by sites) (by sites)).1] at this
  have m : rawHull k Λ (⊤ ⊓ N.pow ι) ((A ⊔ A') ⊔ B.pow ι) ≤ rawHull k Λ (⊤ ⊓ N.pow ι) (A' ⊔ B.pow ι) := by gcongr; exact le_sup_right
  have b := mul_le_mul_of_nonneg_left (unnormalisedHull_le_mul (A := B) h.const l) (exc_nonneg A A')
  rw [dist_eq_excess_add_excess]
  simp only [defect, excess_of_ge₂ (le_top (α := Ω.Sub ι))] at this ⊢
  rw [exc.eq_1 A A'] at b ⊢
  rw [exc.eq_1 A' A, sup_comm A' A]
  linarith [mul_le_mul_of_nonneg_right (rk_mono (le_sup_left (a := A) (b := A'))) (unnormalisedHull_nonneg (k := k) (N := N) (A := B) l)]

end Off

variable (k) (𝒴 : Submonoid (Sys Ω))

def HoldsForSmallDefect (P : ℝ → Ω.Sub Unit → Ω.Sub Unit → Prop) : Prop := ∃ Y ∈ 𝒴, Y.Over k ⊤ ∧ ∃ δ > 0, ∃ S : Set Site, S.Countable ∧
  ∀ ⦃Λ N B⦄, Off k S Λ N B → (sys N B * Y).hull k Λ ≤ (sys N B).hull k Λ + δ * Λ → P Λ N B

def Small (A : Ω.Sub ι) : Prop := ∀ ε > 0, HoldsForSmallDefect k 𝒴 fun Λ N B => defect k Λ N B ⊤ A ≤ ε * (Λ * exc N B)

variable {k 𝒴} [Complete Ω] {P Q R : ℝ → Ω.Sub Unit → Ω.Sub Unit → Prop}

theorem HoldsForSmallDefect.mono₂ (p : HoldsForSmallDefect k 𝒴 P) (q : HoldsForSmallDefect k 𝒴 Q) (A A' : Ω.Sub ι) (h : ∀ ⦃S Λ N B⦄, Off k S Λ N B → On S A → On S A' → P Λ N B → Q Λ N B → R Λ N B) :
    HoldsForSmallDefect k 𝒴 R := by
  obtain ⟨Y, m, y, δ, d, S, s, p⟩ := p
  obtain ⟨Y', m', y', δ', d', S', s', q⟩ := q
  obtain ⟨U, u, a, a'⟩ := Site.exists_large ((eventually_on A).and (eventually_on A'))
  refine ⟨_, mul_mem m m', y.mul y', _, lt_min d d', _, (s.union s').union u, fun Λ N B ⟨r, l, kn, n, b⟩ le => ?_⟩
  have c : k (sys N B).source := by simpa
  refine h ⟨r, l, kn, by sites, by sites⟩ a a' (p ⟨r, l, kn, by sites, by sites⟩ ?_) (q ⟨r, l, kn, by sites, by sites⟩ ?_)
  · grw [Sys.hull_le_mul r (Sys.source_mem_mul c y.source) y' l, mul_assoc, le, min_le_left]
  · grw [Sys.hull_le_mul r (Sys.source_mem_mul c y'.source) y l, mul_assoc, mul_comm Y', le, min_le_right]

theorem Small.const (c : k C) : Small k 𝒴 C := fun ε e => by
  obtain ⟨S, s, o⟩ := exists_on C
  refine ⟨1, one_mem _, .one, 1, one_pos, S, s, fun Λ N B h _ => (h.le_sub c o o le_rfl).trans ?_⟩
  rw [defect, unnormalisedHull_eq_zero (k.inf c (Class.pow _ h.const)) h.nonneg (inf_le_left.trans le_sup_left)]
  simpa using mul_nonneg e.le (mul_nonneg h.nonneg (exc_nonneg N B))

theorem Small.sup (x : Small k 𝒴 A) (y : Small k 𝒴 A') : Small k 𝒴 (A ⊔ A') := fun _ e =>
  (x _ (half_pos e)).mono₂ (y _ (half_pos e)) A A' fun _ _ _ _ h a a' _ _ => by linarith [(h.inf_sup a a').2]

variable (k 𝒴) in
def field : SubField Ω where
  Mem := Small k 𝒴
  top := .const k.top
  inf {_ _ A A'} x y _ e := (x _ (half_pos e)).mono₂ (y _ (half_pos e)) A A' fun _ _ _ _ h a a' _ _ => by linarith [(h.inf_sup a a').1]
  map {_ _ _ _ f A} x ε e := by
    have := x.sup (.const (k.comap (f := f) k.bot)) ε e
    refine this.mono₂ this A A fun _ _ _ _ h a _ p _ => (h.le_sub (k.map k.top) (by sites) (by sites) (map_mono f le_top)).trans ?_
    rwa [h.map_eq (by sites), Lin.Sub.comap_map]
  comap {_ _ _ _ f A} x ε e := (x ε e).mono₂ (x ε e) A A fun _ _ _ _ h a _ p _ =>
    (h.map_eq a f).ge.trans ((h.sub_le (k.map k.top) (by sites) a).trans p)
  closed ι _ := isClosed_of_closure_subset fun A h ε e => by
    obtain ⟨A', x, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
    exact (x _ (half_pos e)).mono₂ (x ε e) A A' fun _ Λ N B h a a' p _ => by
      linarith [h.near a a', mul_le_mul_of_nonneg_right d.le (mul_nonneg h.nonneg (exc_nonneg N B))]
  perm_mem g A x ε e := by
    obtain ⟨Y, m, y, δ, d, S, s, p⟩ := x ε e
    refine ⟨Y, m, y, δ, d, g '' S, s.image g, fun Λ N B h le => ?_⟩
    obtain ⟨N, rfl⟩ : ∃ X, perm g X = N := ⟨perm g⁻¹ N, by simp⟩
    obtain ⟨B, rfl⟩ : ∃ X, perm g X = B := ⟨perm g⁻¹ B, by simp⟩
    have := @p Λ N B ⟨h.rich, h.nonneg, by simpa using h.const, by simpa using on_perm.1 h.source, by simpa using on_perm.1 h.kernel⟩ (by simpa using le)
    simp only [defect] at this ⊢
    rw [← unnormalisedHull_perm g] at this
    simpa [excess_of_ge₂ le_top] using this

theorem exists_covers (r : k.Rich) {X : Sys Ω} (x : X.Over k (field k 𝒴)) {ε : ℝ} (e : 0 < ε) : ∃ Y ∈ 𝒴, Sys.Covers k ε Y X := by
  obtain ⟨C, A, rfl⟩ := X.exists_rep
  obtain ⟨kc, a, pos⟩ := Sys.over_sys.1 x
  have a := a _ (mul_pos (half_pos e) pos)
  obtain ⟨Y, m, y, δ, d, S, s, h⟩ : HoldsForSmallDefect k 𝒴 fun Λ N B => 0 < exc N B → (sys C A * sys N B).hull k Λ ≤ (sys N B).hull k Λ + ε / 2 * Λ := by
    refine a.mono₂ a C A fun S Λ N B h c a p _ q => ?_
    have := (h.sub_le kc c a).trans p
    rw [defect, pow_unit, pow_unit] at this
    rw [sys_mul c a h.source h.kernel, Sys.hull_sys, Sys.hull_sys, excess_inf_sup_of_on_compl₂ c a h.source h.kernel]
    field_simp
    linarith
  obtain ⟨J, big⟩ := exists_nat_gt δ⁻¹
  refine ⟨Y ^ J, pow_mem m J, fun M o Λ l => ?_⟩
  obtain ⟨j, lt, le⟩ : ∃ j ∈ Finset.range J, (M * Y ^ (j + 1)).hull k Λ - (M * Y ^ j).hull k Λ ≤ δ * Λ := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (Nat.cast_pos.1 ((inv_pos.2 d).trans big)).ne') ?_
    rw [Finset.sum_range_sub fun j => (M * Y ^ j).hull k Λ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linear_combination (o.mul (y.pow J)).hull_le l + Sys.hull_nonneg (X := M * Y ^ 0) (k := k) l + Λ * ((inv_lt_iff_one_lt_mul₀ d).1 big).le
  obtain ⟨N, B, T, -, dis, n, b, eq⟩ := (M * Y ^ j).exists_off s
  have w := o.mul (y.pow j)
  obtain ⟨kn, -, p⟩ := Sys.over_sys.1 (eq ▸ w)
  have := @h Λ N B ⟨r, l, kn, by sites, by sites⟩ (by rw [eq, mul_assoc, ← pow_succ]; linarith) p
  have lo := Sys.hull_le_mul r (x.top.mul o).source (y.pow j) l
  have hi := Sys.hull_le_mul r w.source (y.pow (J - j)) l
  rw [eq, ← mul_assoc] at this
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Finset.mem_range.1 lt).le, mul_comm M (Y ^ J)] at hi
  linarith [mul_nonneg e.le l]

end RankTwoForms.Jets.Cover

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Jets.Cover

theorem Jets.exists_over_base_covers {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {V : Variety Ω (Fin 2)} {V' : Variety Ω' (Fin 2)} (e : Change V V')
    {X : Sys Ω'} (x : X.Over V'.const V'.field) {ε : ℝ} (p : 0 < ε) : ∃ Y : Sys Ω, Y.Over V.const V.field ∧ Sys.Covers V'.const ε (e.sys Y) X := by
  let 𝒴 : Submonoid (Sys Ω') :=
    { carrier := e.sys '' {Y | Y.Over V.const V.field}
      one_mem' := ⟨1, .one, Sys.map_one _⟩
      mul_mem' := by rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨_, x.mul y, Sys.map_mul _ V.le x y⟩ }
  suffices V'.field ≤ field V'.const 𝒴 by
    obtain ⟨_, ⟨Y, y, rfl⟩, h⟩ := exists_covers V'.rich (x.mono le_rfl this) p
    exact ⟨Y, y, h⟩
  have unit {A : Ω.Sub Unit} (a : V.field A) : field V'.const 𝒴 (e A) := by
    have top : e (⊤ : Ω.Sub Unit) = ⊤ := by simp
    obtain z | pos := (exc_nonneg ⊤ A).eq_or_lt'
    · rw [top_unique (excess_eq_zero₂.1 z), top]; exact Class.top _
    have y : (sys ⊤ A).Over V.const V.field := Sys.over_sys.2 ⟨V.const.top, a, pos⟩
    have eq : e.sys (sys ⊤ A) = sys ⊤ (e A) := (Sys.map_sys _ V.field.top a).trans (congrArg (sys · _) top)
    have y' : (sys ⊤ (e A)).Over V'.const ⊤ := eq ▸ y.map e.toPartialFieldEmb V.le (fun _ => e.const) fun _ _ => trivial
    obtain ⟨-, -, pos⟩ := Sys.over_sys.1 y'
    obtain ⟨S, s, o⟩ := exists_on (e A)
    refine fun ε p => ⟨_, ⟨_, y, eq⟩, y', _, div_pos p pos, S, s, fun Λ N B h le => ?_⟩
    have c : V'.const (sys N B).source := by simpa using h.const
    have e₁ := Sys.rank_mul_hull c h.nonneg
    have e₂ := Sys.rank_mul_hull (Sys.source_mem_mul y'.source c) h.nonneg
    conv_rhs at e₂ => rw [sys_mul (by sites) o h.source h.kernel]
    simp only [Sys.raw_sys_eq_unnormalisedHull, Sys.rank_mul, Sys.rank_sys] at e₁ e₂
    rw [mul_comm] at le
    have := exc_nonneg N B
    dsimp only [Jets.Cover.defect]
    grw [pow_unit, pow_unit, ← e₁, ← e₂, le]
    exact le_of_eq (by field_simp; ring)
  refine e.generate (fun _ _ _ c => Small.const c) fun ι _ A a => ?_
  obtain _ | _ := isEmpty_or_nonempty ι
  · rw [show e A = ⊤ from top_unique fun y _ => Subsingleton.elim 0 y ▸ zero_mem (e A)]; exact Class.top _
  obtain ⟨S, s, o⟩ := exists_on A
  obtain ⟨Φ, φ, m, o'⟩ := V.rich.ample.exists_packing ι s
  let F := e.toPartialFieldEmb.preimage (field V'.const 𝒴)
  have f := V.field.toClass.pack (V.le m) a
  suffices h : F (A ⊓ (packBase Φ).pow ι) from ((F.closed ι).closure_subset <| Metric.mem_closure_iff.2 fun _ p =>
    F.cancel (On.indep_compl o o').base h (by rw [dist_self]; exact mul_pos p ((rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 φ.base_ne_bot)))).2
  rw [← φ.packs.unpack_pack]
  exact F.toClass.unpack ⟨V.le m, Small.const (e.const m)⟩ ⟨f, unit f⟩

end RankTwoForms
