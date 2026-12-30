import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.SystemModule
import Gln.GaussianModel.RankTwo.Heights.Poles.SubsystemTarget
import Gln.GaussianModel.RankTwo.Points.Values.Basic

namespace RankTwoForms.Same.Side
open GaussianFoundations GaussianFoundations.Galois Maass Points Lin.Sub ValuedField Heights.Complete Filter Topology Set
open Heights (Space)

variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {P : Type} {T U : Set Site} {Γ : K.Sub Unit} {l Λ b : ℝ}

structure Bounded (γ : Weight P) (T : Set Site) (Γ : K.Sub Unit) (B : P → K.Sub Unit) (l Λ b : ℝ) (y : Frame K P × K.Mod Unit) : Prop where
  valid : y.1.Valid
  le : y.2 ≤ y.1.lat
  hull : Off T y → γ.lenHull (Λ * y.1.κ) (lat Γ * y.2) (vanish (lat Γ * y.1.lat) (fun z => B z ⊔ y.1.kernel z) fun _ => l) ≤ b * (y.1.κ * y.1.rank)

namespace Bounded
variable {𝓢 : Component.Surface K P} {B : P → K.Sub Unit} {y : Frame K P × K.Mod Unit}

theorem mul_le (h : Bounded 𝓢.g T Γ B l Λ b y) (on : On T Γ) (o : Off T y) : lat Γ * y.2 ≤ lat Γ * y.1.lat := by
  have := h.valid.lies; have := o.1; have := o.2; exact mul_le_mul_of_apart le_rfl h.le

theorem nonneg (h : Bounded 𝓢.g T Γ B l Λ b y) (on : On T Γ) (o : Off T y) (q : 0 ≤ Λ) : 0 ≤ b :=
  nonneg_of_mul_nonneg_left ((𝓢.g.lenHull_nonneg _ _ (.vanish (.const l) (h.mul_le on o).within) (mul_nonneg q h.valid.κ_pos.le)).trans (h.hull o)) h.valid.unit_pos

theorem padHull_le {V : Space K P} (h : Bounded 𝓢.g T V.source B l Λ b y) (v : V.Valid) (s : T ⊆ V.sites) (on : On T V.source) (oB : ∀ z, On T (B z))
    (e : (𝓢.g fun z => exc (V.source ⊓ B z) (V.kernel z)) = 0) (o : Off V.sites y) (p : 0 ≤ l) (q : 0 ≤ Λ) : padHull 𝓢 V l Λ y ≤ b / V.rank := by
  have i := h.mul_le on (o.mono s); have x := h.valid; have d := (o.mono s).1
  have eq : (V • y.1).lat = lat V.source * y.1.lat := Frame.lat_smul v x o.1
  have top : lat V.source * y.1.lat ≤ sub V.source := eq ▸ (lat_le_sub _).trans (sub.mono inf_le_left)
  rw [padHull, Frame.hull, div_le_iff₀ (x.smul v o.1).unit_pos, Space.vanish, eq]
  refine le_trans ?_ ((h.hull (o.mono s)).trans_eq (by have := v.rank_pos; simp only [κ_smul, toSpace_smul, Space.mul_rank]; field_simp))
  refine (Heights.Poles.lenHull_kernel_le (V' := fun z => V.source ⊓ (B z ⊔ y.1.kernel z)) _ i
    (le_antisymm ((𝓢.g.mono fun z => ?_).trans e.le) (𝓢.g.nonneg fun _ => exc_nonneg ..)) p (mul_nonneg q x.κ_pos.le)).trans (𝓢.g.lenHull_congr fun z => ?_).le
  · have := inf_sup_pow (On.indep on (x.kernel_on z) d) (On.indep (oB z) (x.kernel_on z) d)
    simp only [pow_unit] at this
    refine le_trans (b := exc (V.source ⊓ B z ⊔ y.1.kernel z) (V.kernel z ⊔ y.1.kernel z)) ?_ ((excess_sup_sup ..).trans (by simp))
    rw [this]; gcongr <;> simp
  · rw [vanish_apply, vanish_apply, Hom.map_inf, inf_comm (sub V.source), ← sup_inf_assoc_of_le _ ((twist_le _ p).trans top), inf_comm _ (sub V.source),
      ← inf_assoc, inf_of_le_left (i.trans top)]

end Bounded

theorem exists_pad {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {𝓢 : Component.Surface K Q.P} {A B} (h : Q.IsGeneric 𝓢.g)
    (v : Q.Values 𝓢.g (fnOver S f A) B) (c : U.Countable) (s : T ⊆ U) (u : (U \ T).Infinite) (on : On T Γ) (oA : On T A) (oB : ∀ z, On T (B z)) :
    ∃ a, Q.Values 𝓢.g (fnOver S f A) a ∧ (∀ z, On U (a z)) ∧ ((∀ z, Γ ≤ a z) ∨ ∃ V : Space K Q.P, V.Valid ∧ V.sites = U ∧ V.source = Γ ∧ V.rank ≤ 1 ∧ V.kernel ≤ a ∧
      ∀ y l Λ b, Bounded 𝓢.g T Γ B l Λ b y → Off U y → 0 ≤ l → 0 ≤ Λ → padHull 𝓢 V l Λ y ≤ b / V.rank) := by
  obtain ⟨C, w, o⟩ := h.exists_values_between (M := ⊥) (N := Γ) (Class.inf _ (const_mem_fnField S f Γ) (fnOver_mem S f A)) (by simp) inf_le_left (c.mono s) u
    (Class.inf _ (SitedFieldEmbedding.on _ on) ((fnEmb S f).on oA)) (Class.bot _) on
  simp only [union_eq_right.2 s] at o
  have rank (z) : exc Γ (C z) = rk Γ - rk (Fun.const K Γ ⊓ fnOver S f A) := by rw [excess_of_ge₂ (o z).2.2.1, (o z).2.2.2]
  generalize rk Γ - _ = ρ at rank
  refine ⟨B ⊔ C, by simpa using! v.sup w, fun z => Class.sup _ (On.mono (oB z) s) (o z).1, or_iff_not_imp_left.2 fun n => ?_⟩
  obtain ⟨z, n⟩ := not_forall.1 n
  have valid : Space.Valid ⟨U, Γ, C, ρ⟩ := ⟨c, On.mono on s, (o · |>.1), rank, rank z ▸ (exc_nonneg ..).lt_of_ne' fun e => n (le_sup_of_le_right (excess_eq_zero₂.1 e))⟩
  exact ⟨_, valid, rfl, rfl, (rank z).ge.trans ((excess_le_rk₂ ..).trans (rk_le_one _)), le_sup_right, fun _ _ _ _ b =>
    b.padHull_le valid s on oB ((h.mean_excess₂ ((Q.values_const _ Γ).inf v) w).trans (excess_self₃ _))⟩

end RankTwoForms.Same.Side
