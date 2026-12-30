import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.Main

noncomputable section
namespace RankTwoForms.Arithmetic.Closure
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology

variable {L : Lin} [World L] {Θ : Integers.Theta L} (C : Closure Θ) {I J ι : Type} [Finite ι] (𝒱 : Ultrafilter I) {a : I → LogLeg → C.G → L.Sub ι}

abbrev Seqs : Lin := FieldUltrapower 𝒱 (C.germs C.field).lin

structure IsSeq (a : I → LogLeg → C.G → L.Sub ι) : Prop where
  isFunction (y) : C.IsFunction C.field (a y)
  sites : ∃ S : Set Site, S.Countable ∧ ∀ y t g, On S (a y t g)

def seq (a : I → LogLeg → C.G → L.Sub ι) : (C.Seqs 𝒱).Sub ι := ulim 𝒱 fun y => (C.germs C.field).toLin (C.germ (a y))

namespace IsSeq
variable {C} (h : C.IsSeq a)
include h

theorem hasLim (y : J → I) (t : J → LogLeg) (g : J → C.G) : HasLim fun j => a (y j) (t j) (g j) := let ⟨_, c, o⟩ := h.sites; .of_on c fun _ => o ..

theorem hasLim_germ : HasLim fun y => (C.germs C.field).toLin (C.germ (a y)) := let ⟨_, c, o⟩ := h.sites; .of_on c fun y => by
  have := h.hasLim (fun _ => y) (fun t => t) fun _ => 1
  rw [← (SubField.incl _).on_iff, SubField.incl_toLin (h.isFunction y).mem]
  exact on_ultralimit (.of_forall fun _ => o ..)

theorem mul_left (g : I → C.G) : C.IsSeq fun y t γ => a y t (g y * γ) :=
  ⟨fun y => (h.isFunction y).mul_left _, h.sites.imp fun _ h => ⟨h.1, fun _ _ _ => h.2 ..⟩⟩

end IsSeq

variable [Large L] {𝒱}

omit [Large L] in
variable {C} in
theorem IsFunction.change {a : LogLeg → C.G → L.Sub ι} (h : C.IsFunction C.field a) (b : LogLeg × C.G → L.Sub ι) [HasLim b]
    (d : ∀ ε > 0, ∀ᶠ t in remote, ∀ g, dist (a t g) (b (t, g)) ≤ ε) : C.IsFunction C.field (b ⟨·, ·⟩) ∧ C.germ a = C.germ (b ⟨·, ·⟩) :=
  have k : C.IsFunction C.field (b ⟨·, ·⟩) :=
    .of_near ((HasLim.exists_on b).imp fun _ h => ⟨h.1, fun _ _ => h.2 _⟩) fun ε p => ⟨a, h, (d ε p).mono fun _ d g => (dist_comm ..).trans_le (d g)⟩
  ⟨k, eq_of_forall_dist_le fun ε p => h.dist_le k ((d ε p).mono fun _ d => d 1)⟩

theorem exists_function {X : (FieldUltrapower infinity L).Sub ι} (x : C.germs C.field X) {S : Set Site} (c : S.Countable) (o : On S X) :
    ∃ a, C.IsFunction C.field a ∧ C.germ a = X ∧ ∀ t g, C.field (a t g) ∧ On S (a t g) := by
  obtain ⟨a, h, rfl⟩ := C.germs_iff.1 x
  have := h.hasLim Prod.fst Prod.snd
  obtain ⟨b, _, m, d⟩ := SubField.exists_near_family (fun _ => C.field) fun p : LogLeg × C.G => a p.1 p.2
  obtain ⟨k, e⟩ := h.change b fun ε p => by
    obtain ⟨_, _, f, A, B, x, y, n⟩ := h.near _ (half_pos p)
    exact n.mono fun t n g => (d (t, g) _ (C.field.map (f := f) (C.field.inf x (C.move_mem t g y)))).trans ((le_div_iff₀' two_pos).1 (n g))
  choose Z m s d using fun p => C.field.exists_on_dist_le_distOver c (m p)
  have := HasLim.of_on c s
  have t : Tendsto (fun p => distOver S (b p) (b p)) (comap Prod.fst remote) (𝓝 0) := (tendsto_iff_ultrafilter ..).2 fun 𝒰 l => by
    have := (C.eval (tendsto_iff_comap.2 l) Prod.snd).toPPoint.on x o
    rw [PartialFieldEmb.toPPoint_apply, e, C.eval_germ _ _ k] at this
    exact (on_ultralimit_iff (X := b) c).1 this
  obtain ⟨k, e'⟩ := k.change Z fun ε p => (eventually_comap.1 (t.eventually_le_const p)).mono fun t l g => by grw [dist_comm, d, l (t, g) rfl]
  exact ⟨_, k, (e.trans e').symm, fun _ _ => ⟨m _, s _⟩⟩

theorem exists_seq (X : (C.Seqs 𝒱).Sub ι) : ∃ a, C.IsSeq a ∧ (∀ y t g, C.field (a y t g)) ∧ C.seq 𝒱 a = X := by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  obtain ⟨S, c, o⟩ := HasLim.exists_on X
  choose a h e m using fun y => C.exists_function (SubField.incl_mem _ (X y)) c (SitedFieldEmbedding.on _ (o y))
  exact ⟨a, ⟨h, S, c, fun _ _ _ => (m ..).2⟩, fun _ _ _ => (m ..).1, by simp [seq, e]⟩

variable (𝒱)

def twist (g : I → C.G) : SitedFieldEmbedding (C.Seqs 𝒱) (C.Seqs 𝒱) := .uprod 𝒱 fun y => C.galExt.action (g y)

theorem twist_mul (g h : I → C.G) : C.twist 𝒱 (g * h) = (C.twist 𝒱 h).comp (C.twist 𝒱 g) :=
  SitedFieldEmbedding.ext_ultralimit fun _ _ _ _ => by simp [twist, Action.mul_apply]

variable {𝒱} in
theorem exists_dist (X Y : (C.Seqs 𝒱).Sub ι) : ∃ D : I → C(C.G, ℝ), ∀ g, Tendsto (fun y => D y (g y)) 𝒱 (𝓝 (dist (C.twist 𝒱 g X) Y)) := by
  obtain ⟨⟨X, _, rfl⟩, Y, _, rfl⟩ := And.intro (exists_ultralimit_eq X) (exists_ultralimit_eq Y)
  exact ⟨fun y => ⟨_, (C.galExt.action.continuous (X y)).dist (continuous_const (y := Y y))⟩, fun g => by rw [twist, SitedFieldEmbedding.uprod_ultralimit]; exact tendsto_dist_ultralimit ..⟩

variable {𝒴 : I → Ultrafilter J} {σ : I × J → LogLeg} (big : ∀ y, Tendsto (σ ⟨y, ·⟩) (𝒴 y) remote)

def iteratedEvalEmbedding : SitedFieldEmbedding (C.Seqs 𝒱) (FieldUltrapower (uiter 𝒱 𝒴) L) := (FieldUltraproduct.flatten 𝒱 𝒴 fun _ _ => L).comp (.uprod 𝒱 fun y => (C.eval (big y) 1).toSitedFieldEmbedding)

variable {C 𝒱}

theorem IsSeq.twist (h : C.IsSeq a) (g) : C.twist 𝒱 g (C.seq 𝒱 a) = C.seq 𝒱 fun y t γ => a y t (g y * γ) := by
  have := h.hasLim_germ
  refine (SitedFieldEmbedding.uprod_ultralimit ..).trans (congrArg _ (funext fun y => (SubField.incl _).eq_iff.1 ?_))
  rw [GalExt.incl_action, SubField.incl_toLin (h.isFunction y).mem, SubField.incl_toLin ((h.isFunction y).mul_left _).mem]
  exact C.conj_germ _ (h.isFunction y)

theorem IsSeq.iteratedEvalEmbedding_seq (h : C.IsSeq a) : C.iteratedEvalEmbedding 𝒱 big (C.seq 𝒱 a) = ulim _ fun p => a p.1 (σ p) 1 := by
  have := h.hasLim_germ; have := h.hasLim Prod.fst σ fun _ => 1
  simp only [Closure.iteratedEvalEmbedding, seq, SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.uprod_ultralimit, PartialFieldEmb.toFEmb_apply, SubField.incl_toLin (h.isFunction _).mem, C.eval_germ _ _ (h.isFunction _)]
  exact FieldUltraproduct.flatten_ultralimit (M := fun _ _ => L) fun y z => a y (σ (y, z)) 1

theorem germ_value_mem_field_ultrapower (X : (C.Seqs 𝒱).Sub ι) : C.field.upow _ (C.iteratedEvalEmbedding 𝒱 big X) :=
  let ⟨_, h, m, e⟩ := C.exists_seq X
  ⟨_, h.hasLim Prod.fst σ fun _ => 1, fun _ => m .., e ▸ (h.iteratedEvalEmbedding_seq big).symm⟩

end RankTwoForms.Arithmetic.Closure
