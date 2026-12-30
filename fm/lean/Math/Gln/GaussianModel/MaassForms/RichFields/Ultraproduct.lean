import Gln.GaussianModel.MaassForms.RichFields.Basic
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.GenericMaps

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
open GaussianFoundations.Nullstellensatz (SitedUltraproduct)
variable {I ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] [Finite α] {𝒰 : Ultrafilter I} {K K' K'' : I → Lin} {L : Lin} {S : Set Site}

theorem eventually_forall_of_not_unbounded (u : ¬Unbounded (𝒰 : Filter I)) {C : Type*} [Countable C] {p : C → I → Prop}
    (h : ∀ c, ∀ᶠ i in 𝒰, p c i) : ∀ᶠ i in 𝒰, ∀ c, p c i := by
  by_contra n
  rw [← Ultrafilter.eventually_not] at n
  simp only [not_forall] at n
  obtain ⟨c, hc⟩ := n.choice
  obtain ⟨e, inj⟩ := exists_injective_nat C
  refine u ⟨fun i => e (c i), Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.comp (f := c) (le_cofinite_iff_eventually_ne.2 fun a => ?_)⟩
  rw [eventually_map]
  filter_upwards [hc, h a] with i x y q using x (q ▸ y)

section
variable [∀ i, Sited (K i)] [∀ i, Sited (K' i)] {X Y : ∀ i, (K i).Sub ι} {Z : ∀ i, (K i).Sub κ}

class HasLim (X : ∀ i, (K i).Sub ι) : Prop where
  out : Families.supported K X

namespace HasLim

theorem of_on (c : S.Countable) (h : ∀ i, On S (X i)) : HasLim X := ⟨S, c, h⟩
theorem exists_on (X : ∀ i, (K i).Sub ι) [h : HasLim X] : ∃ S : Set Site, S.Countable ∧ ∀ i, On S (X i) := h.out

theorem of_imp {Y : ∀ i, (K' i).Sub κ} (X : ∀ i, (K i).Sub ι) [HasLim X] (h : ∀ i S, On S (X i) → On S (Y i)) : HasLim Y :=
  let ⟨S, c, o⟩ := exists_on X; of_on c fun i => h i S (o i)

theorem comp {J : Type} (X : ∀ i, (K i).Sub ι) [HasLim X] (f : J → I) : HasLim fun j => X (f j) :=
  let ⟨_, c, o⟩ := exists_on X; of_on c fun _ => o _

instance (priority := high) of_countable [Countable I] : HasLim X := ⟨Families.supported_of_countable⟩
instance const [Sited L] (X : L.Sub ι) : HasLim fun _ : I => X := ⟨Families.supported_const X⟩
instance top : HasLim fun i => (⊤ : (K i).Sub ι) := ⟨Families.top _⟩
instance bot : HasLim fun i => (⊥ : (K i).Sub ι) := ⟨Families.bot _⟩
instance inf [HasLim X] [HasLim Y] : HasLim fun i => X i ⊓ Y i := ⟨Families.inf _ out out⟩
instance sup [HasLim X] [HasLim Y] : HasLim fun i => X i ⊔ Y i := ⟨Families.sup _ out out⟩
protected instance map [HasLim X] (f : Mat ι κ) : HasLim fun i => (X i).map f := ⟨Families.map _ out⟩
protected instance comap [HasLim X] (f : Mat κ ι) : HasLim fun i => (X i).comap f := ⟨Families.comap _ out⟩
protected instance prod [HasLim X] [HasLim Z] : HasLim fun i => (X i).prod (Z i) := ⟨Families.prod _ out out⟩
protected instance tens [HasLim X] [HasLim Z] : HasLim fun i => (X i).tens (Z i) := ⟨Families.tens _ out out⟩
protected instance reindex [HasLim X] (e : ι ≃ κ) : HasLim fun i => (X i).reindex e := ⟨Families.reindex _ out⟩
protected instance left [HasLim X] : HasLim fun i => (X i).left κ := ⟨Families.left _ out⟩
protected instance right [HasLim X] : HasLim fun i => (X i).right κ := ⟨Families.right _ out⟩
protected instance pow {Q : ∀ i, (K i).Sub Unit} [HasLim Q] : HasLim fun i => (Q i).pow κ := ⟨Families.pow _ out⟩
instance finsetInf {β : Type*} (s : Finset β) {X : ∀ i, β → (K i).Sub ι} [∀ a, HasLim (X · a)] : HasLim fun i => s.inf (X i) :=
  ⟨Families.finsetInf _ fun _ _ => out⟩
instance finsetSup {β : Type*} (s : Finset β) {X : ∀ i, β → (K i).Sub ι} [∀ a, HasLim (X · a)] : HasLim fun i => s.sup (X i) :=
  ⟨Families.finsetSup _ fun _ _ => out⟩
protected instance inter {X : ∀ i, α → (K i).Sub ι} [∀ a, HasLim (X · a)] : HasLim fun i => inter (X i) := ⟨Families.inter _ fun _ => out⟩
protected instance pi {X : ∀ i, α → (K i).Sub ι} [∀ a, HasLim (X · a)] : HasLim fun i => Lin.Sub.pi (X i) := ⟨Families.pi _ fun _ => out⟩
protected instance sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ i a, (K i).Sub (ι a)} [∀ a, HasLim (X · a)] :
    HasLim fun i => sigma (X i) := ⟨Families.sigma _ fun _ => out⟩
protected instance perm [HasLim X] (g) : HasLim fun i => perm g (X i) := ⟨Families.perm_mem _ g out⟩
instance point [HasLim X] (x : ∀ i, Point (K i) (K' i)) : HasLim fun i => x i (X i) := of_imp X fun i _ => (x i).on
instance fEmb [HasLim X] (σ : ∀ i, SitedFieldEmbedding (K i) (K' i)) : HasLim fun i => σ i (X i) := of_imp X fun i _ => (σ i).on

theorem partialFieldEmb_apply {F : ∀ i, SubField (K i)} [HasLim X] (σ : ∀ i, PartialFieldEmb (F i) (K' i)) (h : ∀ i, F i (X i)) : HasLim fun i => σ i (X i) :=
  of_imp X fun i _ ⟨T, l, c, e⟩ => ⟨T, l, c, fun g f => by rw [← (σ i).map_perm g (h i), e g f]⟩

protected instance ite (p : I → Prop) [DecidablePred p] [HasLim X] [HasLim Y] : HasLim fun i => if p i then X i else Y i := by
  obtain ⟨S, c, o⟩ := exists_on X; obtain ⟨T, c', o'⟩ := exists_on Y
  exact of_on (c.union c') fun i => by split; exacts [On.inl (o i), On.inr (o' i)]

end HasLim
end

variable [∀ i, Tensor (K i)] [∀ i, Tensor (K' i)] [∀ i, Tensor (K'' i)]

variable (𝒰 K) in
@[irreducible] def FieldUltraproduct : Lin := (UltraOn.exists_tensor 𝒰 (.supported K)).choose

abbrev FieldUltrapower (𝒰 : Ultrafilter I) (L : Lin) [Tensor L] : Lin := FieldUltraproduct 𝒰 fun _ => L

variable (𝒰 K) in
theorem FieldUltraproduct.spec : ∃ (_ : Tensor (FieldUltraproduct 𝒰 K)) (Λ : SitedUltraproduct 𝒰 K (FieldUltraproduct 𝒰 K)), Λ.Termwise := by
  unfold FieldUltraproduct; exact (UltraOn.exists_tensor 𝒰 (.supported K)).choose_spec

instance FieldUltraproduct.tensor : Tensor (FieldUltraproduct 𝒰 K) := (FieldUltraproduct.spec 𝒰 K).choose

variable (𝒰 K) in
def FieldUltraproduct.ultra : SitedUltraproduct 𝒰 K (FieldUltraproduct 𝒰 K) := (FieldUltraproduct.spec 𝒰 K).choose_spec.choose

instance FieldUltraproduct.termwise : (FieldUltraproduct.ultra 𝒰 K).Termwise := (FieldUltraproduct.spec 𝒰 K).choose_spec.choose_spec

variable (𝒰) in
def ulim (X : ∀ i, (K i).Sub ι) : (FieldUltraproduct 𝒰 K).Sub ι := (FieldUltraproduct.ultra 𝒰 K).lim X

theorem FieldUltraproduct.ultra_lim (X : ∀ i, (K i).Sub ι) : (FieldUltraproduct.ultra 𝒰 K).lim X = ulim 𝒰 X := rfl

theorem exists_ultralimit_eq (Y : (FieldUltraproduct 𝒰 K).Sub ι) : ∃ X : ∀ i, (K i).Sub ι, HasLim X ∧ ulim 𝒰 X = Y :=
  let ⟨X, h, e⟩ := (FieldUltraproduct.ultra 𝒰 K).surjective Y; ⟨X, ⟨h⟩, e⟩

section
open HasLim (out)
variable (X Y : ∀ i, (K i).Sub ι) (Z : ∀ i, (K i).Sub κ) [HasLim X] [HasLim Y] [HasLim Z]

@[simp] theorem ultralimit_top₂ : ulim 𝒰 (fun i => (⊤ : (K i).Sub ι)) = ⊤ := UltraOn.lim_top _
@[simp] theorem ultralimit_bot : ulim 𝒰 (fun i => (⊥ : (K i).Sub ι)) = ⊥ := UltraOn.lim_bot _
@[simp] theorem ultralimit_inf : ulim 𝒰 (fun i => X i ⊓ Y i) = ulim 𝒰 X ⊓ ulim 𝒰 Y := UltraOn.lim_inf _ out out
@[simp] theorem ultralimit_sup : ulim 𝒰 (fun i => X i ⊔ Y i) = ulim 𝒰 X ⊔ ulim 𝒰 Y := UltraOn.lim_sup _ out out
@[simp] theorem ultralimit_map₂ (f : Mat ι κ) : ulim 𝒰 (fun i => (X i).map f) = (ulim 𝒰 X).map f := UltraOn.lim_map _ f out
@[simp] theorem ultralimit_comap (f : Mat κ ι) : ulim 𝒰 (fun i => (X i).comap f) = (ulim 𝒰 X).comap f := UltraOn.lim_comap _ f out
@[simp] theorem ultralimit_prod₂ : ulim 𝒰 (fun i => (X i).prod (Z i)) = (ulim 𝒰 X).prod (ulim 𝒰 Z) := UltraOn.lim_prod _ out out
@[simp] theorem ultralimit_tens : ulim 𝒰 (fun i => (X i).tens (Z i)) = (ulim 𝒰 X).tens (ulim 𝒰 Z) := UltraOn.lim_tens _ out out
@[simp] theorem ultralimit_reindex (e : ι ≃ κ) : ulim 𝒰 (fun i => (X i).reindex e) = (ulim 𝒰 X).reindex e := UltraOn.lim_reindex _ e out
@[simp] theorem ultralimit_left : ulim 𝒰 (fun i => (X i).left κ) = (ulim 𝒰 X).left κ := UltraOn.lim_left _ out
@[simp] theorem ultralimit_right : ulim 𝒰 (fun i => (X i).right κ) = (ulim 𝒰 X).right κ := UltraOn.lim_right _ out
@[simp] theorem ultralimit_pow (Q : ∀ i, (K i).Sub Unit) [HasLim Q] : ulim 𝒰 (fun i => (Q i).pow κ) = (ulim 𝒰 Q).pow κ := UltraOn.lim_pow _ out
@[simp] theorem ultralimit_perm (g) : ulim 𝒰 (fun i => perm g (X i)) = perm g (ulim 𝒰 X) := (FieldUltraproduct.ultra 𝒰 K).lim_perm g out

@[simp] theorem ultralimit_finsetInf {β : Type*} (s : Finset β) (X : ∀ i, β → (K i).Sub ι) [∀ a, HasLim (X · a)] :
    ulim 𝒰 (fun i => s.inf (X i)) = s.inf fun a => ulim 𝒰 (X · a) := UltraOn.lim_finsetInf _ fun _ _ => out
@[simp] theorem ultralimit_finsetSup {β : Type*} (s : Finset β) (X : ∀ i, β → (K i).Sub ι) [∀ a, HasLim (X · a)] :
    ulim 𝒰 (fun i => s.sup (X i)) = s.sup fun a => ulim 𝒰 (X · a) := UltraOn.lim_finsetSup _ fun _ _ => out
@[simp] theorem ultralimit_inter (X : ∀ i, α → (K i).Sub ι) [∀ a, HasLim (X · a)] :
    ulim 𝒰 (fun i => inter (X i)) = inter fun a => ulim 𝒰 (X · a) := UltraOn.lim_inter _ fun _ => out
@[simp] theorem ultralimit_pi (X : ∀ i, α → (K i).Sub ι) [∀ a, HasLim (X · a)] :
    ulim 𝒰 (fun i => Lin.Sub.pi (X i)) = .pi fun a => ulim 𝒰 (X · a) := UltraOn.lim_pi _ fun _ => out
@[simp] theorem ultralimit_sigma {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ i a, (K i).Sub (ι a)) [∀ a, HasLim (X · a)] :
    ulim 𝒰 (fun i => sigma (X i)) = sigma fun a => ulim 𝒰 (X · a) := UltraOn.lim_sigma _ fun _ => out

variable (𝒰)

theorem tendsto_rk_ultralimit : Tendsto (fun i => rk (X i)) 𝒰 (𝓝 (rk (ulim 𝒰 X))) := UltraOn.tendsto_rk _ out
theorem tendsto_exc_ultralimit : Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 (exc (ulim 𝒰 X) (ulim 𝒰 Y))) := UltraOn.tendsto_excess₂ _ out out
theorem tendsto_dist_ultralimit : Tendsto (fun i => dist (X i) (Y i)) 𝒰 (𝓝 (dist (ulim 𝒰 X) (ulim 𝒰 Y))) := UltraOn.tendsto_dist _ out out

theorem ultralimit_natural₂ (E : ∀ {L : Lin}, L.Sub ι → L.Sub κ → L.Sub μ) (h : ∀ {L L' : Lin} (φ : Hom L L') X Z, φ (E X Z) = E (φ X) (φ Z)) :
    (HasLim fun i => E (X i) (Z i)) ∧ ulim 𝒰 (fun i => E (X i) (Z i)) = E (ulim 𝒰 X) (ulim 𝒰 Z) := by
  let P := (Families.supported K).toClass
  let π i : Hom P.lin (K i) := (term i).comp P.incl
  have s {ι : Type} [Finite ι] (A : P.lin.Sub ι) : Families.supported K fun i => π i A := P.incl_mem A
  have o {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) (x : HasLim X) : ∃ A, X = fun i => π i A :=
    ⟨P.toLin (family X) (by simpa [P] using x.out), by simp [π]⟩
  obtain ⟨A, rfl⟩ := o X ‹_›; obtain ⟨B, rfl⟩ := o Z ‹_›
  simp only [← h]; exact ⟨⟨s _⟩, h ((FieldUltraproduct.ultra 𝒰 K).limHom π s) A B⟩

variable {𝒰 X Y} {c : ℝ}

theorem ultralimit_le_iff : ulim 𝒰 X ≤ ulim 𝒰 Y ↔ Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 0) := UltraOn.lim_le_iff _ out out
theorem ultralimit_eq_iff : ulim 𝒰 X = ulim 𝒰 Y ↔ Tendsto (fun i => dist (X i) (Y i)) 𝒰 (𝓝 0) := UltraOn.lim_eq_iff _ out out
theorem ultralimit_mono₄ (l : ∀ᶠ i in 𝒰, X i ≤ Y i) : ulim 𝒰 X ≤ ulim 𝒰 Y := UltraOn.lim_mono _ out out l
theorem ultralimit_congr₄ (l : ∀ᶠ i in 𝒰, X i = Y i) : ulim 𝒰 X = ulim 𝒰 Y := UltraOn.lim_congr _ out out l

theorem rk_ultralimit_eq (h : Tendsto (fun i => rk (X i)) 𝒰 (𝓝 c)) : rk (ulim 𝒰 X) = c := tendsto_nhds_unique (tendsto_rk_ultralimit 𝒰 X) h
theorem rk_ultralimit_le (h : ∀ᶠ i in 𝒰, rk (X i) ≤ c) : rk (ulim 𝒰 X) ≤ c := le_of_tendsto (tendsto_rk_ultralimit 𝒰 X) h
theorem le_rk_ultralimit (h : ∀ᶠ i in 𝒰, c ≤ rk (X i)) : c ≤ rk (ulim 𝒰 X) := ge_of_tendsto (tendsto_rk_ultralimit 𝒰 X) h
theorem excess_ultralimit_le (h : ∀ᶠ i in 𝒰, exc (X i) (Y i) ≤ c) : exc (ulim 𝒰 X) (ulim 𝒰 Y) ≤ c := le_of_tendsto (tendsto_exc_ultralimit 𝒰 X Y) h
theorem le_excess_ultralimit (h : ∀ᶠ i in 𝒰, c ≤ exc (X i) (Y i)) : c ≤ exc (ulim 𝒰 X) (ulim 𝒰 Y) := ge_of_tendsto (tendsto_exc_ultralimit 𝒰 X Y) h
theorem dist_ultralimit_le (h : ∀ᶠ i in 𝒰, dist (X i) (Y i) ≤ c) : dist (ulim 𝒰 X) (ulim 𝒰 Y) ≤ c := le_of_tendsto (tendsto_dist_ultralimit 𝒰 X Y) h
theorem le_dist_ultralimit (h : ∀ᶠ i in 𝒰, c ≤ dist (X i) (Y i)) : c ≤ dist (ulim 𝒰 X) (ulim 𝒰 Y) := ge_of_tendsto (tendsto_dist_ultralimit 𝒰 X Y) h

theorem ultralimit_eq_bot_iff : ulim 𝒰 X = ⊥ ↔ Tendsto (fun i => rk (X i)) 𝒰 (𝓝 0) :=
  rk_eq_zero.symm.trans ⟨(· ▸ tendsto_rk_ultralimit 𝒰 X), rk_ultralimit_eq⟩

theorem on_ultralimit (h : ∀ᶠ i in 𝒰, On S (X i)) : On S (ulim 𝒰 X) := (FieldUltraproduct.ultra 𝒰 K).on_lim out h

theorem isPacking_ultralimit {Φ : ∀ i, (K i).Sub (ι ⊕ Unit)} [HasLim Φ] (h : ∀ i, IsPacking (Φ i)) : IsPacking (ulim 𝒰 Φ) :=
  (FieldUltraproduct.ultra 𝒰 K).isPacking_lim out h

theorem HasLim.natural₂ (X : ∀ i, (K i).Sub ι) [HasLim X] (Z : ∀ i, (K i).Sub κ) [HasLim Z] (E : ∀ {L : Lin}, L.Sub ι → L.Sub κ → L.Sub μ)
    (h : ∀ {L L' : Lin} (φ : Hom L L') X Z, φ (E X Z) = E (φ X) (φ Z)) : HasLim fun i => E (X i) (Z i) := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty I
  exacts [.of_countable, (ultralimit_natural₂ (pure i) X Z E h).1]

protected instance HasLim.turn (Θ : ∀ i, (K i).Sub (Unit ⊕ Unit)) [HasLim Θ] : HasLim fun i => turn (Θ i) (X i) :=
  .natural₂ Θ X turn map_turn

@[simp] theorem ultralimit_turn (Θ : ∀ i, (K i).Sub (Unit ⊕ Unit)) (X : ∀ i, (K i).Sub ι) [HasLim Θ] [HasLim X] :
    ulim 𝒰 (fun i => turn (Θ i) (X i)) = turn (ulim 𝒰 Θ) (ulim 𝒰 X) := (ultralimit_natural₂ 𝒰 Θ X turn map_turn).2

end

instance FieldUltraproduct.complete_of_unbounded [Unbounded (𝒰 : Filter I)] : Complete (FieldUltraproduct 𝒰 K) :=
  (FieldUltraproduct.ultra 𝒰 K).complete Families.closed_supported

instance FieldUltraproduct.complete [∀ i, Complete (K i)] : Complete (FieldUltraproduct 𝒰 K) := by
  by_cases u : Unbounded (𝒰 : Filter I)
  · exact complete_of_unbounded
  refine ⟨fun {ι} _ => Metric.complete_of_convergent_controlled_sequences (fun n => 1 / (n + 1)) (fun _ => by positivity) fun Y h => ?_⟩
  choose X m e using fun n => exists_ultralimit_eq (Y n)
  choose S c o using fun n => HasLim.exists_on (X n)
  have t : ∀ᶠ i in 𝒰, ∀ p : {p : ℕ × ℕ // p.1 ≤ p.2}, dist (X p.1.1 i) (X p.1.2 i) ≤ 1 / (p.1.1 + 1) :=
    eventually_forall_of_not_unbounded u fun p => (tendsto_dist_ultralimit 𝒰 (X _) (X _)).eventually_le_const (by rw [e, e]; exact h _ _ _ le_rfl p.2)
  have (i : I) : ∃ Z : (K i).Sub ι, On (⋃ n, S n) Z ∧ (CauchySeq (X · i) → Tendsto (X · i) atTop (𝓝 Z)) := by
    by_cases q : CauchySeq (X · i)
    · obtain ⟨Z, z⟩ := cauchySeq_tendsto_of_complete q
      exact ⟨Z, On.of_tendsto z (.of_forall fun n => On.mono (o n i) (Set.subset_iUnion S n)), fun _ => z⟩
    · exact ⟨⊤, by simp [q]⟩
  choose Z oz z using this
  have := HasLim.of_on (Set.countable_iUnion c) oz
  refine ⟨ulim 𝒰 Z, tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  refine e n ▸ dist_ultralimit_le (t.mono fun i t => le_of_tendsto (tendsto_const_nhds.dist (z i ?_)) ((eventually_ge_atTop n).mono fun k l => t ⟨(n, k), l⟩))
  exact cauchySeq_of_le_tendsto_0' _ (fun a b l => t ⟨(a, b), l⟩) tendsto_one_div_add_atTop_nhds_zero_nat

instance FieldUltraproduct.isRich [∀ i, IsRich (K i)] : IsRich (FieldUltraproduct 𝒰 K) := ⟨(FieldUltraproduct.ultra 𝒰 K).rich fun _ => IsRich.out⟩

section
variable [Tensor L]

variable (𝒰 L) in
def udiag : SitedFieldEmbedding L (FieldUltrapower 𝒰 L) := (FieldUltraproduct.ultra 𝒰 fun _ => L).diagonal

@[simp] theorem ulim_const_eq_ultrapowerDiagonal (X : L.Sub ι) : ulim 𝒰 (fun _ => X) = udiag 𝒰 L X := rfl

theorem ultralimit_eq_diagonal_iff {X : I → L.Sub ι} [HasLim X] {Y : L.Sub ι} : ulim 𝒰 X = udiag 𝒰 L Y ↔ Tendsto X 𝒰 (𝓝 Y) := by
  rw [← ulim_const_eq_ultrapowerDiagonal, ultralimit_eq_iff, ← tendsto_iff_dist_tendsto_zero]

end
end Maass
