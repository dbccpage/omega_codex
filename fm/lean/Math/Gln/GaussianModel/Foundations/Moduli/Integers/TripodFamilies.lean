import Gln.GaussianModel.Foundations.Moduli.Tripod.SameLimit
import Gln.GaussianModel.Foundations.Moduli.Regular.Limit

noncomputable section
namespace GaussianFoundations.Moduli.SpecZ
open Lin.Sub Filter Topology Galois Set Tripod
open Nullstellensatz (SitedUltraproduct)
variable {L Ω Ω' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {ε δ : ℝ}

structure TripodQuotientFamily (L : Lin) (ι : Type) extends Rough L ι where
  top : L.Sub ι

namespace TripodQuotientFamily
variable (S : TripodQuotientFamily L ι) {P : Class L}

def value (f : L.Sub ι → Ω.Sub ι) : Rough Ω ι := S.toRough.map fun Y => (f Y ⊔ f S.zero) ⊓ f S.top

def image (f : L.Sub ι → Ω.Sub ι) : TripodQuotientFamily Ω ι := ⟨S.toRough.map f, f S.top⟩

structure Over (P : Class L) : Prop where
  mem : S.In P
  top : P S.top
  mono : Monotone S.A
  anti_x : Antitone S.x
  anti_m : Antitone S.m

variable {S}

theorem Over.image (h : S.Over P) (σ : PHom P Ω) {Q : Class Ω} (l : ∀ X : L.Sub ι, P X → Q (σ X)) : (S.image (σ ·)).Over Q :=
  ⟨h.mem.map l, l _ h.top, fun s t l => σ.mono (h.mem.2 s).1 (h.mem.2 t).1 (h.mono l), fun s t l => σ.mono (h.mem.2 t).2.1 (h.mem.2 s).2.1 (h.anti_x l),
    fun s t l => σ.mono (h.mem.2 t).2.2 (h.mem.2 s).2.2 (h.anti_m l)⟩

theorem Over.value_in (h : S.Over P) {Q : Class Ω} {f} (l : ∀ X, P X → Q (f X)) : (S.value f).In Q :=
  h.mem.map fun X m => Q.inf (Q.sup (l X m) (l _ h.mem.1)) (l _ h.top)

theorem Over.map_value (h : S.Over P) {Q : Class Ω} (σ : PHom Q Ω') {f g} (l : ∀ X, P X → Q (f X) ∧ σ (f X) = g X) :
    (S.value f).map (σ ·) = S.value g :=
  (Rough.map_map ..).trans (h.mem.map_congr fun X m => by simp [l X m, l _ h.mem.1, l _ h.top, Q.sup])

theorem Over.exists_on [Sited L] (h : S.Over P) : ∃ T : Set Site, T.Countable ∧ S.Over (P ⊓ On T) :=
  let ⟨T, c, z, t, a, x, m⟩ := Site.exists_large ((eventually_on S.zero).and <| (eventually_on S.top).and <| (eventually_on_chain (.inl h.mono)).and <|
    (eventually_on_chain (.inr h.anti_x)).and (eventually_on_chain (.inr h.anti_m)))
  ⟨T, c, { h with mem := ⟨⟨h.mem.1, z⟩, fun s => ⟨⟨(h.mem.2 s).1, a s⟩, ⟨(h.mem.2 s).2.1, x s⟩, (h.mem.2 s).2.2, m s⟩⟩, top := ⟨h.top, t⟩ }⟩

end TripodQuotientFamily

theorem close_map [ByRanks] (p : 0 < ε) : ∃ δ > 0, ∀ ⦃Ω Ω' : Lin⦄ [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] ⦃ι κ : Type⦄ [Finite ι] [Finite κ]
    ⦃V : Rough Ω ι⦄ ⦃V' : Rough Ω κ⦄ ⦃F : SubField Ω⦄ (σ : PartialFieldEmb F Ω'), V.In F.toClass → V'.In F.toClass →
      (V.Close δ V' → (V.map (σ ·)).Close ε (V'.map (σ ·))) ∧ ((V.map (σ ·)).Close δ (V'.map (σ ·)) → V.Close ε V') := by
  obtain ⟨δ, d, h⟩ := descends p
  refine ⟨δ, d, fun Ω Ω' _ _ _ _ ι κ _ _ V V' F σ m m' => ?_⟩
  have ex {ι : Type} [Finite ι] {V : Rough Ω ι} (m : V.In F.toClass) : ∃ W : Rough F.lin ι, W.map (F.incl ·) = V :=
    ⟨V.map (F.toLin ·), (Rough.map_map ..).trans ((m.map_congr fun _ => F.incl_toLin).trans Rough.map_id)⟩
  obtain ⟨V, rfl⟩ := ex m
  obtain ⟨V', rfl⟩ := ex m'
  exact ⟨fun k => (h F.incl k).map σ.toSitedFieldEmbedding, fun k => (h (V := V) (V' := V') σ.toSitedFieldEmbedding k).map F.incl⟩

section
variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [Tensor Ω] (Λ : SitedUltraproduct 𝒰 K Ω)

private def FamilyConvergesTo (X : ∀ i, (K i).Sub ι) (Y : Ω.Sub ι) : Prop := Families.supported K X ∧ Λ.lim X = Y

structure Tends (V : ∀ i, Rough (K i) ι) (W : Rough Ω ι) : Prop where
  unit (i) : (V i).unit = W.unit
  zero : FamilyConvergesTo Λ (fun i => (V i).zero) W.zero
  A (t) : FamilyConvergesTo Λ (fun i => (V i).A t) (W.A t)
  x (t) : FamilyConvergesTo Λ (fun i => (V i).x t) (W.x t)
  m (t) : FamilyConvergesTo Λ (fun i => (V i).m t) (W.m t)
  on : ∃ S : Set Site, S.Countable ∧ W.In (On S) ∧ ∀ i, (V i).In (On S)

variable {Λ} {X X' : ∀ i, (K i).Sub ι} {Y Y' : Ω.Sub ι} {V : ∀ i, Rough (K i) ι} {V' : ∀ i, Rough (K i) κ} {W : Rough Ω ι} {W' : Rough Ω κ}

private theorem FamilyConvergesTo.inf (h : FamilyConvergesTo Λ X Y) (k : FamilyConvergesTo Λ X' Y') : FamilyConvergesTo Λ (fun i => X i ⊓ X' i) (Y ⊓ Y') :=
  ⟨Families.inf _ h.1 k.1, by rw [Λ.lim_inf h.1 k.1, h.2, k.2]⟩
private theorem FamilyConvergesTo.sup (h : FamilyConvergesTo Λ X Y) (k : FamilyConvergesTo Λ X' Y') : FamilyConvergesTo Λ (fun i => X i ⊔ X' i) (Y ⊔ Y') :=
  ⟨Families.sup _ h.1 k.1, by rw [Λ.lim_sup h.1 k.1, h.2, k.2]⟩
private theorem FamilyConvergesTo.left (h : FamilyConvergesTo Λ X Y) : FamilyConvergesTo Λ (fun i => (X i).left κ) (Y.left κ) := ⟨Families.left _ h.1, by rw [Λ.lim_left h.1, h.2]⟩
private theorem FamilyConvergesTo.right (h : FamilyConvergesTo Λ X Y) : FamilyConvergesTo Λ (fun i => (X i).right κ) (Y.right κ) := ⟨Families.right _ h.1, by rw [Λ.lim_right h.1, h.2]⟩
private theorem FamilyConvergesTo.exc (h : FamilyConvergesTo Λ X Y) (k : FamilyConvergesTo Λ X' Y') : Tendsto (fun i => exc (X i) (X' i)) 𝒰 (𝓝 (exc Y Y')) := h.2 ▸ k.2 ▸ Λ.tendsto_excess₂ h.1 k.1
private theorem FamilyConvergesTo.le (h : FamilyConvergesTo Λ X Y) (k : FamilyConvergesTo Λ X' Y') (l : ∀ i, X i ≤ X' i) : Y ≤ Y' := h.2 ▸ k.2 ▸ Λ.lim_mono h.1 k.1 (.of_forall l)

theorem Tends.near (h : Tends Λ V W) (n : ∀ i, (V i).Near δ) : W.Near δ where
  unit_pos := (nonempty_of_neBot (𝒰 : Filter I)).elim fun i => h.unit i ▸ (n i).unit_pos
  mono s t l := (h.A s).le (h.A t) fun i => (n i).toValid.mono l
  anti_x s t l := (h.x t).le (h.x s) fun i => (n i).anti_x l
  anti_m s t l := (h.m t).le (h.m s) fun i => (n i).anti_m l
  zero_le t := h.zero.le (((h.A t).inf (h.x t)).inf (h.m t)) fun i => (n i).zero_le t
  le t := (h.A t).le ((h.x 0).inf (h.m 0)) fun i => (n i).le t
  rk_near t p a q c r := le_of_tendsto' ((((((h.A t).inf (h.x a)).inf (h.m c)).exc h.zero).div_const _).sub_const _).abs
    fun i => h.unit i ▸ (n i).rk_near t p a q c r

theorem Tends.rank (h : Tends Λ V W) (k : Tends Λ V' W') (τ) : Tendsto (fun i => (V i).rank (V' i) τ) 𝒰 (𝓝 (W.rank W' τ)) := by
  have null : FamilyConvergesTo Λ (fun i => (V i).null (V' i)) (W.null W') := FamilyConvergesTo.sup (FamilyConvergesTo.left h.zero) (FamilyConvergesTo.right k.zero)
  simp only [Rough.rank, h.unit, k.unit]
  refine (FamilyConvergesTo.exc ?_ null).div_const _
  induction τ with
  | zero => exact null
  | box p q => exact .sup (.inf (FamilyConvergesTo.left (((h.A _).inf (h.x _)).inf (h.m _))) (FamilyConvergesTo.right (((k.A _).inf (k.x _)).inf (k.m _)))) null
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b

variable [Λ.Termwise]

theorem Tends.perm (h : Tends Λ V W) (g) : Tends Λ (fun i => (V i).map (perm g ·)) (W.map (perm g ·)) :=
  have k {X} {Y : Ω.Sub ι} (h : FamilyConvergesTo Λ X Y) : FamilyConvergesTo Λ (fun i => Sited.perm g (X i)) (Sited.perm g Y) :=
    ⟨Families.perm_mem _ g h.1, by rw [Λ.lim_perm g h.1, h.2]⟩
  have ⟨_, c, o, o'⟩ := h.on
  ⟨h.unit, k h.zero, fun t => k (h.A t), fun t => k (h.x t), fun t => k (h.m t), _, c.image g, o.map fun _ o => On.image o g,
    fun i => (o' i).map fun _ o => On.image o g⟩

variable (Λ) in
theorem TripodQuotientFamily.Over.tends [World L] [Sheaves L] [Places L] {c : SmoothCurve L} {S : TripodQuotientFamily L ι} (h : S.Over c.Alg) (x : ∀ i, c.Valued (K i)) :
    Tends Λ (fun i => S.value (x i ·)) (S.value (c.limit Λ x ·)) :=
  have v {X : L.Sub ι} (a : c.Alg X) : FamilyConvergesTo Λ (x · X) (c.limit Λ x X) := ⟨c.supported_values x a, rfl⟩
  have k {X : L.Sub ι} (a : c.Alg X) := ((v a).sup (v h.mem.1)).inf (v h.top)
  have ⟨T, n, o⟩ := h.exists_on
  ⟨fun _ => rfl, k h.mem.1, fun t => k (h.mem.2 t).1, fun t => k (h.mem.2 t).2.1, fun t => k (h.mem.2 t).2.2, T, n,
    o.value_in fun _ m => PPoint.on _ m.1 m.2, fun _ => o.value_in fun _ m => PPoint.on _ m.1 m.2⟩

end

theorem close_lim [ByRanks] (p : 0 < ε) : ∃ δ > 0, ∀ ⦃I : Type⦄ ⦃𝒰 : Ultrafilter I⦄ ⦃K : I → Lin⦄ [∀ i, Tensor (K i)] [∀ i, Complete (K i)] ⦃Ω : Lin⦄
    [Tensor Ω] [Complete Ω] ⦃Λ : SitedUltraproduct 𝒰 K Ω⦄ [Λ.Termwise] ⦃ι κ : Type⦄ [Finite ι] [Finite κ] ⦃V V'⦄ ⦃W : Rough Ω ι⦄ ⦃W' : Rough Ω κ⦄,
      Tends Λ V W → Tends Λ V' W' → (∀ i, (V i).Close δ (V' i)) → W.Close ε W' := by
  obtain ⟨δ, d, s, ranks⟩ := ByRanks.out ε p
  refine ⟨δ, d, fun I 𝒰 K _ _ Ω _ _ Λ _ ι κ _ _ V V' W W' h h' k => ?_⟩
  obtain ⟨S, c, w, v⟩ := h.on
  obtain ⟨S', c', w', v'⟩ := h'.on
  obtain ⟨g, far⟩ := Site.exists_disjoint c' c
  replace k i := (Rough.close_perm_right (g := g)).2 (k i)
  obtain ⟨i, near⟩ := (s.eventually_all.2 fun τ _ => (h.rank (h'.perm g) τ).eventually_mem (Metric.closedBall_mem_nhds _ d)).exists
  exact Rough.close_perm_right.1 (ranks ⟨S, v i, (v' i).map fun _ o => On.compl (On.image o g) far⟩ ⟨S, w, w'.map fun _ o => On.compl (On.image o g) far⟩
    (k i) (h.near (k · |>.left)) ((h'.perm g).near (k · |>.right)) near)

end GaussianFoundations.Moduli.SpecZ
