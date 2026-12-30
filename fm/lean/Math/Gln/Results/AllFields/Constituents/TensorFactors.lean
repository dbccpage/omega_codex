import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Order.Zorn
import Mathlib.Basic.Complex.Basic

set_option autoImplicit false

open Module Submodule

namespace SectionsAndComplements.Close.Gs.Con
variable {M : Type} [AddCommGroup M] [Module ℂ M]

def St (𝒟 : Set (End ℂ M)) (V : Submodule ℂ M) : Prop := ∀ D ∈ 𝒟, ∀ x ∈ V, D x ∈ V

variable {𝒟 : Set (End ℂ M)}

theorem st_sSup {c : Set (Submodule ℂ M)} (h : ∀ V ∈ c, St 𝒟 V) : St 𝒟 (sSup c) := fun D d _ m =>
  (sSup_le fun V v x mx => mem_sSup_of_mem v (h V v D d x mx) : sSup c ≤ (sSup c).comap D) m

theorem exists_max {U C N : Submodule ℂ M} (fg : U.FG) (sC : St 𝒟 C) (le : C ≤ N) (ne : ¬ U ≤ C) :
    ∃ W, St 𝒟 W ∧ C ≤ W ∧ W ≤ N ∧ ¬ U ≤ W ∧ ∀ V, St 𝒟 V → W ≤ V → V ≤ N → V = W ∨ U ≤ V := by
  obtain ⟨W, cw, max⟩ := zorn_le_nonempty₀ {V | St 𝒟 V ∧ V ≤ N ∧ ¬ U ≤ V} (fun c hc ch y hy => by
    refine ⟨sSup c, ⟨st_sSup fun V v => (hc v).1, sSup_le fun V v => (hc v).2.1, fun l => ?_⟩, fun z hz => le_sSup hz⟩
    obtain ⟨x, hx, ux⟩ := (fg_iff_compact U).1 fg c _ ⟨y, hy⟩ ch.directedOn (isLUB_sSup c) l
    exact (hc hx).2.2 ux) C ⟨sC, le, ne⟩
  exact ⟨W, max.1.1, cw, max.1.2.1, max.1.2.2, fun V s a b => (em (U ≤ V)).symm.imp_left fun n => le_antisymm (max.2 ⟨s, b, n⟩ a) a⟩

theorem sum_rank_one {I : Type} [AddCommGroup I] [Module ℂ I] (t : End ℂ I) [FiniteDimensional ℂ (LinearMap.range t)] :
    ∃ (s : ℕ) (ψ : Fin s → Dual ℂ I) (x : Fin s → I), t = ∑ i, (ψ i).smulRight (x i) := by
  let b := finBasis ℂ (LinearMap.range t)
  refine ⟨_, fun i => b.coord i ∘ₗ t.rangeRestrict, fun i => (b i).1, LinearMap.ext fun x => ?_⟩
  rw [LinearMap.sum_apply]
  exact (congrArg Subtype.val (b.sum_repr (t.rangeRestrict x))).symm.trans (AddSubmonoidClass.coe_finsetSum _ _)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type} [∀ v, AddCommGroup (I v)] [∀ v, Module ℂ (I v)]
  (H : ∀ v, End ℂ (I v) →ₐ[ℂ] End ℂ M) (com : ∀ v w s t, v ≠ w → Commute (H v s) (H w t))
include com

theorem exists_prod : ∃ Φ : (∀ v, End ℂ (I v)) →* End ℂ M, (∀ v t, Φ (Pi.mulSingle v t) = H v t) ∧
    ∀ P : End ℂ M → Prop, P 1 → (∀ a b, P a → P b → P (a * b)) → ∀ t, (∀ v, P (H v (t v))) → P (Φ t) := by
  let ϕ (v) : End ℂ (I v) →* End ℂ M := ⟨⟨H v, map_one _⟩, map_mul _⟩
  have c : Pairwise fun v w => ∀ s t, Commute (ϕ v s) (ϕ w t) := fun v w n s t => com v w s t n
  refine ⟨MonoidHom.noncommPiCoprod ϕ c, fun v t => MonoidHom.noncommPiCoprod_mulSingle ϕ v t, fun P one mul t h => ?_⟩
  rw [MonoidHom.noncommPiCoprod_apply]
  exact Finset.noncommProd_induction _ _ _ P mul one fun v _ => h v

theorem exists_fixed (fin : ∀ v f, ∃ t, FiniteDimensional ℂ (LinearMap.range t) ∧ H v t f = f) (a : ∀ v, I v) (φ : ∀ v, Dual ℂ (I v))
    (one : ∀ v, φ v (a v) = 1) {W : Submodule ℂ M} (ne : W ≠ ⊤) (sW : ∀ v t, ∀ x ∈ W, H v t x ∈ W) :
    ∃ y ∉ W, ∀ v, H v ((φ v).smulRight (a v)) y = y := by
  suffices h : ∀ s : Finset ι, ∃ y ∉ W, ∀ v ∈ s, H v ((φ v).smulRight (a v)) y = y from
    let ⟨y, n, e⟩ := h .univ; ⟨y, n, fun v => e v (Finset.mem_univ v)⟩
  intro s
  induction s using Finset.induction with
  | empty => simpa [eq_top_iff'] using ne
  | insert v s vs ih =>
    obtain ⟨y, n, e⟩ := ih
    obtain ⟨t, fd, ht⟩ := fin v y
    obtain ⟨k, ψ, x, rfl⟩ := sum_rank_one t
    have mul (x : I v) (ψ : Dual ℂ (I v)) : H v ((φ v).smulRight x) (H v (ψ.smulRight (a v)) y) = H v (ψ.smulRight x) y := by
      rw [← End.mul_apply, ← map_mul]
      congr 2
      ext z; simp [one]
    obtain ⟨i, hi⟩ : ∃ i, H v ((ψ i).smulRight (a v)) y ∉ W := by
      by_contra! c
      refine n (ht ▸ ?_)
      rw [map_sum, LinearMap.sum_apply]
      exact sum_mem fun i _ => mul (x i) (ψ i) ▸ sW _ _ _ (c i)
    refine ⟨_, hi, fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | ws
    · exact mul _ _
    · rw [← End.mul_apply, (com w v _ _ fun c => vs (c ▸ ws)).eq, End.mul_apply, e w ws]

variable {G : ι → Type} [∀ v, Group (G v)] (σ : ∀ v, Representation ℂ (G v) (I v))
  (dec : ∀ D ∈ 𝒟, ∀ v, ∃ g, D * H v (σ v g) ∈ 𝒟 ∧ ∀ t, Commute (D * H v (σ v g)) (H v t))
include dec

omit com [Fintype ι] [DecidableEq ι] in
theorem split_one {D} (d : D ∈ 𝒟) (v) : ∃ D' ∈ 𝒟, ∃ g, D' = D * H v (σ v g) ∧ D = D' * H v (σ v g⁻¹) ∧ ∀ t, Commute D' (H v t) :=
  let ⟨g, m, c⟩ := dec D d v
  ⟨_, m, g, rfl, by rw [mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, mul_one], c⟩

theorem split_all {Φ : (∀ v, End ℂ (I v)) →* End ℂ M} (hΦ : ∀ v t, Φ (Pi.mulSingle v t) = H v t) {D} (d : D ∈ 𝒟) :
    ∃ D' ∈ 𝒟, ∃ u, D = D' * Φ u ∧ ∀ v t, Commute D' (H v t) := by
  suffices h : ∀ s : Finset ι, ∃ D' ∈ 𝒟, ∃ u, D = D' * Φ u ∧ ∀ v ∈ s, ∀ t, Commute D' (H v t) from
    let ⟨D', m, u, e, c⟩ := h .univ; ⟨D', m, u, e, fun v => c v (Finset.mem_univ v)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨D, d, 1, by simp, by simp⟩
  | insert v s vs ih =>
    obtain ⟨D', m, u, e, c⟩ := ih
    obtain ⟨D'', m', g, e1, e2, c'⟩ := split_one H σ dec m v
    refine ⟨D'', m', Pi.mulSingle v (σ v g⁻¹) * u, by rw [map_mul, hΦ, ← mul_assoc, ← e2, e], fun w hw t => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | ws
    · exact c' t
    · exact e1 ▸ (c w ws t).mul_left (com v w _ _ fun c => vs (c ▸ ws))

theorem exists_constituent (fin : ∀ v f, ∃ t, FiniteDimensional ℂ (LinearMap.range t) ∧ H v t f = f) (act : ∀ v g, H v (σ v g) ∈ 𝒟)
    [Nontrivial M] {U : Submodule ℂ M} (fg : U.FG) (gen : ∀ V, St 𝒟 V → U ≤ V → V = ⊤)
    {Y : ι → Type} [∀ v, AddCommGroup (Y v)] [∀ v, Module ℂ (Y v)] (τ : ∀ v, Representation ℂ (G v) (Y v))
    (irr : ∀ v, Nontrivial (Y v) ∧ ∀ W : Submodule ℂ (Y v), (∀ g, ∀ x ∈ W, τ v g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (A : ∀ v, Submodule ℂ (I v)) (q : ∀ v, I v →ₗ[ℂ] Y v)
    (hq : ∀ v, (A v).map (q v) = ⊤ ∧ ∀ g, ∀ x ∈ A v, σ v g x ∈ A v ∧ q v (σ v g x) = τ v g (q v x)) :
    ∃ N₀ N, St 𝒟 N₀ ∧ St 𝒟 N ∧ N₀ < N ∧ (∀ V, St 𝒟 V → N₀ ≤ V → V ≤ N → V = N₀ ∨ V = N) ∧
      (∀ v, ∃ T : Y v →ₗ[ℂ] M, (∃ u, T u ∉ N₀) ∧ ∀ u, T u ∈ N ∧ ∀ g, T (τ v g u) - H v (σ v g) (T u) ∈ N₀) ∧
      ∃ e : End ℂ M, (∀ f, e f ∈ N) ∧ (∃ y, e y ∉ N₀) ∧ ∀ D, (∀ v t, Commute D (H v t)) → Commute D e := by
  obtain ⟨Φ, hΦ, ind⟩ := exists_prod H com
  have pick (v) : ∃ a ∈ A v, ∃ l : Dual ℂ (Y v), l (q v a) = 1 := by
    obtain ⟨u, u0⟩ := @exists_ne _ (irr v).1 0
    obtain ⟨a, m, rfl⟩ : u ∈ (A v).map (q v) := (hq v).1 ▸ mem_top
    exact ⟨a, m, Projective.exists_dual_eq_one ℂ u0⟩
  choose a ha l hl using pick
  let φ (v) : Dual ℂ (I v) := l v ∘ₗ q v
  have one (v) : φ v (a v) = 1 := hl v
  let ε (v) : End ℂ (I v) := (φ v).smulRight (a v)
  have cΦ {D} (c : ∀ v t, Commute D (H v t)) (t) : Commute D (Φ t) :=
    ind (Commute D) (.one_right D) (fun _ _ => .mul_right) t fun v => c v _
  have sΦ {V : Submodule ℂ M} (t) (s : ∀ v, ∀ x ∈ V, H v (t v) x ∈ V) : ∀ x ∈ V, Φ t x ∈ V :=
    ind (fun f => ∀ x ∈ V, f x ∈ V) (fun _ m => m) (fun _ _ p r x m => p _ (r x m)) t s
  obtain ⟨W, sW, -, -, uW, mW⟩ := exists_max (𝒟 := 𝒟 ∪ {D | ∃ v t, D = H v t}) (C := ⊥) (N := ⊤) fg (fun D _ x m => by simp [(mem_bot ℂ).1 m]) le_top
    fun c => bot_ne_top (gen ⊥ (fun D _ x m => by simp [(mem_bot ℂ).1 m]) c)
  have hW (v t) := sW (H v t) (.inr ⟨v, t, rfl⟩)
  obtain ⟨y, yW, fix⟩ := exists_fixed H com fin a φ one (W := W) (fun c => uW (le_top.trans c.ge)) hW
  have ey : Φ ε y = y := ind (fun f => f y = y) rfl (fun _ _ p r => by rw [End.mul_apply, r, p]) ε fix
  let N := sInf {V | St 𝒟 V ∧ W ≤ V ∧ y ∈ V}
  have sN : St 𝒟 N := fun D d x m => mem_sInf.2 fun V v => v.1 D d x (mem_sInf.1 m V v)
  have WN : W ≤ N := le_sInf fun V v => v.2.1
  have yN : y ∈ N := mem_sInf.2 fun V v => v.2.2
  let C := sSup {V | St 𝒟 V ∧ V ≤ W.comap (Φ ε)}
  have sC : St 𝒟 C := st_sSup fun V v => v.1
  have WC : W ≤ C := le_sSup ⟨fun D d => sW D (.inl d), sΦ ε fun v => hW v _⟩
  have yC : y ∉ C := fun c => yW (ey ▸ (sSup_le fun V v => v.2 : C ≤ W.comap (Φ ε)) c)
  obtain ⟨N₀, s₀, c₀, le, y₀, max⟩ := exists_max (C := N ⊓ C) (fg_span_singleton y) (fun D d x m => ⟨sN D d x m.1, sC D d x m.2⟩) inf_le_left
    fun c => yC (c (mem_span_singleton_self y)).2
  rw [span_singleton_le_iff_mem] at y₀
  refine ⟨N₀, N, s₀, sN, lt_of_le_of_ne le fun c => y₀ (c ▸ yN), fun V s p r => (max V s p r).imp_right fun c =>
    le_antisymm r (sInf_le ⟨s, ((le_inf WN WC).trans c₀).trans p, c (mem_span_singleton_self y)⟩), fun v => ?_,
    Φ ε, fun f => ?_, ⟨y, ey.symm ▸ y₀⟩, fun D c => cΦ c ε⟩
  · let L : I v →ₗ[ℂ] M := LinearMap.applyₗ y ∘ₗ (H v).toLinearMap ∘ₗ LinearMap.smulRightₗ (φ v)
    have hL (x) : L x = H v ((φ v).smulRight x) y := rfl
    have eqv (g x) : L (σ v g x) = H v (σ v g) (L x) := by
      rw [hL, hL, ← End.mul_apply, ← map_mul]
      congr 2
      ext z; simp
    have kill (b) (m : b ∈ A v) (z : q v b = 0) : L b ∈ C := by
      refine mem_sSup_of_mem (s := span ℂ {x | ∃ b ∈ A v, q v b = 0 ∧ ∃ f, x = H v ((φ v).smulRight b) f}) ?_ (subset_span ⟨b, m, z, y, rfl⟩)
      refine ⟨fun D d x hx => ?_, span_le.2 ?_⟩
      · refine mem_comap.1 (span_le.2 ?_ hx)
        rintro _ ⟨b, m, z, f, rfl⟩
        obtain ⟨D', -, g, -, rfl, c⟩ := split_one H σ dec d v
        refine subset_span ⟨σ v g⁻¹ b, ((hq v).2 _ b m).1, by rw [((hq v).2 _ b m).2, z, map_zero], D' f, ?_⟩
        rw [← End.mul_apply, ← End.mul_apply, mul_assoc, ← map_mul, (c _).eq]
        congr 3
        ext z; simp
      · rintro _ ⟨b, -, z, f, rfl⟩
        have e : ε * Pi.mulSingle v ((φ v).smulRight b) = ε * Pi.mulSingle v 0 := funext fun w => by
          by_cases c : w = v
          · subst c; ext x; simp [ε, φ, z]
          · simp [c]
        show Φ ε _ ∈ W
        rw [← hΦ, ← End.mul_apply, ← map_mul, e, map_mul, hΦ]
        simp
    let B := A v ⊓ N.comap L
    have sB (g x) (m : x ∈ B) : σ v g x ∈ B := ⟨((hq v).2 g x m.1).1, show L _ ∈ N from eqv g x ▸ sN _ (act v g) _ m.2⟩
    have aB : a v ∈ B := ⟨ha v, show L _ ∈ N from (hL _).symm ▸ (fix v).symm ▸ yN⟩
    have top : B.map (q v) = ⊤ := ((irr v).2 _ (by rintro g _ ⟨x, m, rfl⟩; exact ⟨_, sB g x m, ((hq v).2 g x m.1).2⟩)).resolve_left fun c => by
      have z : q v (a v) = 0 := (mem_bot ℂ).1 (c ▸ mem_map_of_mem aB)
      simpa [z] using hl v
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (q v ∘ₗ B.subtype) (by rw [LinearMap.range_comp, range_subtype, top])
    have sec (u) : q v (s u) = u := LinearMap.congr_fun hs u
    have key (b) (m : b ∈ B) (z : q v b = 0) : L b ∈ N₀ := c₀ ⟨m.2, kill b m.1 z⟩
    refine ⟨L ∘ₗ B.subtype ∘ₗ s, ⟨q v (a v), fun c => y₀ ?_⟩, fun u => ⟨(s u).2.2, fun g => ?_⟩⟩
    · have k := key _ (sub_mem (s (q v (a v))).2 aB) (by rw [map_sub, sec, sub_self])
      rw [map_sub, hL (a v), fix] at k
      simpa using sub_mem c k
    · have k := key _ (sub_mem (s (τ v g u)).2 (sB g _ (s u).2)) (by rw [map_sub, sec, ((hq v).2 g _ (s u).2.1).2, sec, sub_self])
      rwa [map_sub, eqv] at k
  · let X := ⨅ t, N.comap (Φ (ε * t))
    have mX {x} : x ∈ X ↔ ∀ t, Φ (ε * t) x ∈ N := mem_iInf _
    have sX : St 𝒟 X := fun D d x m => mX.2 fun t => by
      obtain ⟨D', d', u, rfl, c⟩ := split_all H com σ dec hΦ d
      rw [← End.mul_apply, ← mul_assoc, ← (cΦ c _).eq, mul_assoc, ← map_mul, mul_assoc]
      exact sN _ d' _ (mX.1 m _)
    have yX : y ∈ X := mX.2 fun t => by
      rw [← ey, ← End.mul_apply, ← map_mul]
      refine (span_singleton_le_iff_mem y N).2 yN (sΦ _ (fun v x m => ?_) y (mem_span_singleton_self y))
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 m
      have e : (ε * t * ε) v = φ v (t v (a v)) • ε v := by ext z; simp [ε, smul_smul, mul_comm]
      rw [e, map_smul, map_smul, LinearMap.smul_apply, fix]
      exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self y))
    have top := gen X sX ((mW X (by
      rintro D (d | ⟨v, s, rfl⟩)
      · exact sX D d
      · exact fun x m => mX.2 fun t => by
          rw [← hΦ, ← End.mul_apply, ← map_mul, mul_assoc]
          exact mX.1 m _) (fun x m => mX.2 fun t => WN (sΦ _ (fun v => hW v _) x m)) le_top).resolve_left fun c => yW (c ▸ yX))
    simpa using mX.1 (top ▸ mem_top : f ∈ X) 1

end SectionsAndComplements.Close.Gs.Con
