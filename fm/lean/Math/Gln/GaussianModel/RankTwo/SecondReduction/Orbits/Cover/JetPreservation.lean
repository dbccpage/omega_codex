import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.CollisionComparison
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.ArcCover
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Basic

noncomputable section
namespace RankTwoForms.Points.Far.Chart
open GaussianFoundations Maass Planes Filter Polynomial Topology Finset RankTwoForms.Integers.Orbits
open RankTwoForms.Integers.Orbits.Cover (coord ofDigitBasis_expand_mul exists_fermat)
open GaussianFoundations.Motives (Qbar)
open Angle (Jordan tile node jordan_tile jordan_univ volume_tile)
open MeasureTheory (volume)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {α κ κ' : Type} [Finite κ] [Finite κ']
  {a m σ : ℝ} {w : α → F.I → Qbar} {D : α →₀ ℝ} {A : α → F.K.Sub Unit} {T : F.scale → Qbar[X] → Qbar[X]} (P : F.Chart) {Γ Γ' : F.K.Res.Sub κ}

variable (Γ) in
def Stable : Prop := ∀ ⦃T⦄, F.Turn T → Γ ≤ (P.conj κ κ T).preimage Γ

theorem run_mem_ideal (t : F.Turn T) (z : 0 ≤ a) {y} (h : y ∈ P.high.res.ideal (F.pow P.u a)) : P.high.res.run T y ∈ P.high.res.ideal (F.pow P.u a) := by
  obtain ⟨p⟩ | ⟨φ⟩ := t
  · exact Acts.smul_mem_ideal _ p (isPoly_pow P.u_mem a) h
  · have o := isArc (F := F) 0 jordan_univ
    rw [← P.zeros_eq z] at h ⊢
    simpa only [zero_add, map_one] using! P.subst_mem_ideal (b := 0) (zero_mem _) (zero_mem _) 1 φ (by simp) o o.density (fun _ _ _ => o.exists_dvd trivial) z h

theorem stable_deep (z : 0 ≤ a) (l : a ≤ Nat.card κ) : P.Stable (P.low.res.deep κ a) := fun _ t _ h => by
  rw [Lin.Map.mem_preimage, P.conj_apply t.isOper, P.toU_mem_deep z l]; exact P.run_mem_ideal t z ((P.mem_deep_iff z).1 h)

theorem toU_mem_window (z : 0 ≤ a) (z' : 0 ≤ m) (l : m ≤ Nat.card κ') {y} :
    P.toU κ' y ∈ P.low.res.window κ' Γ a m ↔ P.toU κ (P.high.res.smul (F.pow P.u a) y) ∈ Γ ⊔ P.low.res.deep κ (a + m) := by
  obtain ⟨n, x, e⟩ := (P.high.res.exists_emb (y - P.toZ κ' (P.toU κ' y))).exists
  rw [← toZ_Ψ] at e
  have := le_sup_right (a := Γ) (P.low.res.raise_mem_deep (κ' := κ) z z' ((P.mem_deep_iff z').2 (e ▸ P.ideal_anti z' l (P.sub_toZ_mem y))))
  rw [P.raise_eq z, e, map_sub, map_sub] at this
  rw [Acts.window, Lin.Map.mem_preimage, P.raise_eq z, ← add_mem_cancel_left this, sub_add_cancel]

theorem divides_rotate (φ) : F.Divides (fun i => (P.u i).comp (C 1 * X + C (F.angle φ i))) P.u := by
  obtain ⟨n, b⟩ := sub_mem P.u_mem (comp_mem_bases P.u_mem (one_mem _) (angle_mem φ))
  refine ⟨1, one_mem _, fun i => C ((F.q i : ℕ) : Qbar)⁻¹ * (P.u i - (P.u i).comp (C 1 * X + C (F.angle φ i))), ⟨n, ?_⟩, .of_forall fun i => by
    rw [← mul_assoc, ← C_mul]; simp⟩
  filter_upwards [b, P.unit] with i b c
  have m {x} (h : Powers (W.Integral (W.primes.div (F.p i))) x) : C x ∈ liftsRing (F.integersAtPrime i).subtype := ⟨C ⟨_, F.mem_integersAtPrime.2 h⟩, by simp⟩
  obtain ⟨g, h, e⟩ := exists_fermat (S := liftsRing (F.integersAtPrime i).subtype) (F.prime_q i) ⟨X, by simp⟩ (m (powers_intEmb _ (-φ i))) (m (powers_fermat ..))
  have q : C ((F.q i : ℕ) : Qbar)⁻¹ * C ((F.q i : ℕ) : Qbar) = 1 := by rw [← C_mul]; simp
  refine ⟨?_, (natDegree_C_mul_le ..).trans b.2⟩
  convert mul_mem (neg_mem (m (powers_inv_int c))) h using 1
  rw [map_neg, C_neg, sub_neg_eq_add, sub_neg_eq_add] at e
  simp only [u, coord, mul_comp, C_comp, sub_comp, pow_comp, X_comp, C_1, one_mul, angle]
  linear_combination -C ((F.q i : ℕ) : Qbar)⁻¹ * C (P.c i : Qbar)⁻¹ * e - C (P.c i : Qbar)⁻¹ * g * q

variable {P}

namespace Stable
variable (h : P.Stable Γ)
include h

theorem run_mem (t : F.Turn T) {y} (m : P.toU κ y ∈ Γ) : P.toU κ (P.high.res.run T y) ∈ Γ := by
  have := P.toU_eq_zero.2 (P.run_mem_ideal t (by positivity) (P.sub_toZ_mem (κ := κ) y))
  rw [map_sub, map_sub, sub_eq_zero, ← P.conj_apply t.isOper] at this
  exact this ▸ Lin.Map.mem_preimage.1 (h t m)

theorem sup (k : P.Stable Γ') : P.Stable (Γ ⊔ Γ') := fun _ t => sup_le ((h t).trans (by gcongr; simp)) ((k t).trans (by gcongr; simp))

theorem excess_top_sup_arc_eq_count_div (z : 0 ≤ a) (k : a ≤ Nat.card κ) {d r : ℕ} (l : r < d) : exc ⊤ (Γ ⊔ P.arc 0 (tile d r) a κ) = P.low.res.count Γ a / d := by
  have e (Y Z : F.K.Res.Sub κ) : exc ⊤ (Y.left Unit ⊔ Z.left Unit) = exc ⊤ (Y ⊔ Z) := by
    have := rk_sup_add_inf (Y.left Unit) (Z.left Unit)
    rw [show Y.left Unit ⊓ Z.left Unit = (Y ⊓ Z).left Unit by ext; simp [forall_and]] at this
    simp [excess_of_ge₂ le_top] at this ⊢; linarith [rk_sup_add_inf Y Z]
  rw [sup_comm, Acts.count, ← e, ← e]
  refine P.excess_top_arc_left_sup_eq_div ?_ z k l
  rintro _ ⟨T, t, rfl⟩ x m
  simp only [Lin.Sub.mem_left, Lin.Map.left_apply] at m ⊢
  exact fun k => Lin.Map.mem_preimage.1 (h t (m k))

theorem window (z : 0 ≤ a) (z' : 0 ≤ m) (l : m ≤ Nat.card κ') (l' : a + m ≤ Nat.card κ) : P.Stable (P.low.res.window κ' Γ a m) := by
  have k := h.sup (P.stable_deep (by positivity) l')
  have raise {x} (i : x ∈ P.low.res.window κ' Γ a m) := (P.toU_mem_window z z' l).1 ((P.toU_toZ x).symm ▸ i)
  rintro _ (⟨p⟩ | ⟨φ⟩)
  · intro x i
    rw [Lin.Map.mem_preimage, P.conj_apply (.mul p), P.toU_mem_window z z' l, ← Acts.smul, Acts.smul_comm _ (isPoly_pow P.u_mem a) p]
    exact k.run_mem (.mul p) (raise i)
  obtain rfl | p := z'.eq_or_lt
  · exact fun _ _ => Lin.Map.mem_preimage.2 (Acts.deep_le_window _ z z' (by simp))
  refine Lin.Map.image_le_iff.1 (excess_eq_zero₂.1 (le_antisymm (ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (tendsto_id.mono_left nhdsWithin_le_nhds) ?_) (exc_nonneg ..)))
  filter_upwards [Ioo_mem_nhdsGT p] with θ ⟨p, lt⟩
  have a' : 0 ≤ a + θ := by positivity
  have m' := sub_nonneg.2 lt.le
  have l'' : m - θ ≤ Nat.card κ' := by linarith
  have key φ {x} (i : x ∈ P.low.res.window κ' Γ a m) : P.conj κ' κ' (F.subst 1 (F.angle φ)) x ∈ P.low.res.window κ' Γ (a + θ) (m - θ) := by
    have b := comp_mem_bases P.u_mem (one_mem _) (angle_mem φ)
    obtain ⟨f, p, e⟩ := (P.divides_rotate φ).exists_smul P.toPolys b z p
    have := k.run_mem (.mul p) (k.run_mem (.rotate φ) (raise i))
    rw [Acts.run_smul _ (Turn.rotate φ).isOper (isPoly_pow P.u_mem a) (isPoly_pow b a) (by simp [subst, pow]), ← Acts.smul, Acts.smul_comm _ p (isPoly_pow b a)] at this
    rwa [P.conj_apply (Turn.rotate φ).isOper, P.toU_mem_window a' m' l'', e, add_add_sub_cancel]
  grw [excess_mono₃ (Lin.Map.image_le_iff.2 fun _ i => Lin.Map.mem_preimage.2 (key φ i)) le_rfl]
  rw [excess_of_ge₂ (show P.low.res.window κ' Γ a m ≤ _ from fun x i => by
    simpa [show F.subst 1 (F.angle 0) = fun _ p => p by ext1; ext1; simp [subst, angle], P.conj_apply .id] using key 0 i),
    Acts.rk_window _ _ a' m' l'', Acts.rk_window _ _ z z' l, add_add_sub_cancel, Acts.count_eq _ _ a, Acts.count_eq _ _ (a + θ), sup_comm Γ, sup_comm Γ, id]
  have := excess_sup_right_le (P.low.res.deep κ a) (P.low.res.deep κ (a + θ)) Γ
  rw [excess_of_ge₂ (by gcongr; linarith), excess_of_ge₂ (by gcongr; linarith), Acts.rk_deep _ z, Acts.rk_deep _ a', min_eq_left (by linarith), min_eq_left (by linarith)] at this
  linarith

end Stable

namespace Collision
variable {x : Row α P.low} (h : P.Collision w D A x)
include h

theorem red_collision {J} (o : F.IsArc J .univ) (f : mass D + 1 ≤ Nat.card κ) :
    (P.high.res.oper κ κ P.Φ).preimage (ValuedField.red (P.collision κ w D A J)) = ValuedField.red (x.relations κ A D) := by
  have l : mass D ≤ Nat.card κ := by linarith
  refine eq_of_le_of_rk_le (fun y m => ?_) ?_
  · have := Lin.Map.mem_preimage.1 (h.compare o f (Lin.Map.mem_preimage.1 m))
    rwa [P.arc_eq_deep (by positivity) le_rfl, Acts.deep_eq_bot _ le_rfl, sup_bot_eq, ← toU_emb, ← toZ_eq, toU_toZ] at this
  have := (excess_inf_inf_le_sum_excess D.support (fun _ => ⊤) fun k => P.high.cond κ (F.modulus (w k) J (D k + 0)) (A k)).trans_eq <|
    sum_congr rfl (g := fun k => D k * (1 - rk (A k))) fun k _ => by
      rw [add_zero, excess_of_ge₂ le_top, P.high.rk_cond (F.isMonic_modulus (h.int k) o.density (h.nonneg k)) (by simpa using (le_mass h.nonneg k).trans l) (P.sites_high ▸ h.on k)]; simp
  rw [inf_top, excess_of_ge₂ le_top, rk_top] at this
  rw [rk_preimage_Φ, Spec.rk_eq, Spec.rk_eq, x.rk_relations h.on h.nonneg l, Polys.collision]; linarith

theorem stable_red (f : mass D + 1 ≤ Nat.card κ) : P.Stable (ValuedField.red (x.relations κ A D)) := by
  intro T t y m
  rw [Lin.Map.mem_preimage]
  obtain @⟨g, p⟩ | ⟨φ⟩ := t
  · have := h.oper_mem (κ' := κ) ((IsOper.mul p).comp P.isOper_Φ) (fun k => isMonic_high (x.isMonic_root k (h.nonneg k)))
      (fun k _ => .of_forall fun i p => by rw [Φ, ofDigitBasis_expand_mul _ _ (two_le_q _)]; exact (dvd_mul_right ..).mul_left _) (by linarith) (h.relations_eq (κ := κ) ▸ m)
    rwa [← Acts.run_run _ (.mul p) P.isOper_Φ, ← AddMonoidHom.comp_apply (P.high.res.run P.Φ), ← toZ, ← P.conj_apply (.mul p)] at this
  have o := (Turn.rotate (F := F) φ).isOper
  have u := isArc (F := F) 0 jordan_univ
  rw [← h.red_collision (u.add φ) f, Lin.Map.mem_preimage] at m
  rw [← h.red_collision u f, Lin.Map.mem_preimage, P.high.res.emb_injective (a₁ := P.high.res.oper κ κ P.Φ (P.conj κ κ (F.subst 1 (F.angle φ)) y))
    (a₂ := P.high.res.oper κ κ (F.subst 1 (F.angle φ)) (P.high.res.oper κ κ P.Φ y)) (by rw [← toZ_eq, P.toZ_conj o degree_subst, Acts.emb_oper_of_le _ o degree_subst, toZ_eq])]
  have q k {J} (o : F.IsArc J .univ) := F.isMonic_modulus (h.int k) o.density (add_nonneg (h.nonneg k) le_rfl)
  refine P.high.oper_mem_red o (fun y m => Lin.Sub.mem_finsetInf.2 fun k i => oper_mem_cond _ (h.stable k) (q k (u.add φ)) (q k u) o (Width.fits_of_le degree_subst le_rfl)
    (.of_forall fun i p => ?_) (Lin.Sub.mem_finsetInf.1 m k i)) m
  simp only [subst, mul_comp, modulus, pow_comp, equation, Polynomial.prod_comp]
  exact (pow_dvd_pow_of_dvd (dvd_of_eq ((prod_congr rfl fun j _ => by simp [angle]; ring).trans (prod_map ..).symm)) _).mul_right _

theorem stable_window (z : 0 ≤ a) (z' : 0 ≤ m) (l : m ≤ Nat.card κ) : P.Stable (x.window κ A D a m) := by
  obtain ⟨n, k⟩ := exists_nat_ge (max (mass D + 1) (a + m))
  rw [← Nat.card_fin n, max_le_iff] at k
  rw [x.window_eq (κ := Fin n) h.nonneg (by linarith) h.on z z' l]; exact (h.stable_red k.1).window z z' l k.2

end Collision

theorem stable_jets [Infinite α] {x : Row α P.low} (h : P.Collision w 0 A x) (j : x.HasJets A σ) (z : 0 ≤ m) (l : m ≤ Nat.card κ) : P.Stable (x.jets κ A m) :=
  fun _ t => le_of_tendsto_of_tendsto (j.tendsto z l) (((Lin.Map.continuous_preimage _).tendsto _).comp (j.tendsto z l))
    ((Row.eventually_le_half_mass α 0).mono fun _ k => Collision.stable_window ⟨h.int, h.pt, h.on, k.1⟩ k.2.2 z l t)

end RankTwoForms.Points.Far.Chart
