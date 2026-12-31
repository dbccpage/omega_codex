import Gln.GaussianModel.Foundations.ChargedBits.SitePermutations
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.Defs

namespace Maass.HardSubspace₂
open GaussianFoundations GaussianFoundations.TestsBoundedBy Maass.First Lin.Sub
variable {K : Type} [Field K] [NumberField K] {L : Lin} [Ranked L] {ι : Type} [Finite ι] {a : AddMonoid.End L.M}

theorem isClosed_sends {G} (g : IsGraph G a) : IsClosed {p : L.Sub ι × L.Sub ι | ∀ x ∈ p.1, (fun i => a (x i)) ∈ p.2} := by
  simp only [← g.sends]; exact isClosed_le (by fun_prop) (by fun_prop)

omit [Ranked L] in
theorem keepers_graph {G b} (g : IsGraph G a) : b ∈ stabilizerSubring G ↔ Commute a b := by
  refine ⟨fun h => DFunLike.ext _ _ fun u => (g _).1 (h (Sum.elim (fun _ => u) fun _ => a u) ((g _).2 rfl)), fun h x m => (g _).2 ?_⟩
  exact (DFunLike.congr_fun h.eq _).trans (congrArg b ((g _).1 m))

variable [Degrees L]

theorem isMorphism_zero : IsMorphism a 0 ↔ a ∈ ends Neutral := mor_zero

namespace Heights
variable (H : Heights K L) {X : L.Sub ι}

theorem Const.neutral {H : Heights K L} (h : H.Const X) : Neutral X := ⟨h.1, h.2⟩

theorem const_iff : H.Const X ↔ Neutral X ∧ ∀ I k, Good I k → kept (H.act k) X :=
  ⟨fun h => ⟨h.neutral, fun _ _ => h.keeps⟩, fun h => ⟨h.1.1, h.1.2, h.2 _ _⟩⟩

def consts : Class L where
  Mem := H.Const
  top := H.const_iff.2 ⟨Class.top _, fun _ _ _ => Class.top _⟩
  inf h h' := H.const_iff.2 ⟨Class.inf _ h.neutral h'.neutral, fun _ _ g => (kept _).inf (h.keeps g) (h'.keeps g)⟩
  map h := H.const_iff.2 ⟨Class.map _ h.neutral, fun _ _ g => (kept _).map (h.keeps g)⟩
  comap h := H.const_iff.2 ⟨Class.comap _ h.neutral, fun _ _ g => (kept _).comap (h.keeps g)⟩

theorem consts_iff : H.consts X ↔ H.Const X := .rfl

theorem exists_morphism {I k} (g : Good I k) : ∃ D, IsMorphism (H.act k) D := let ⟨_, s⟩ := exists_small g.adm; ⟨_, H.act_morphism g s⟩

theorem closed_consts : H.consts.Closed := fun ι _ => IsSeqClosed.isClosed fun X Y h t =>
  H.const_iff.2 ⟨(closed_neutral ι).isSeqClosed (fun n => Const.neutral (h n)) t, fun _ _ g =>
    let ⟨_, _, e, _⟩ := H.exists_morphism g
    (isClosed_sends e).mem_of_tendsto (t.prodMk_nhds t) (.of_forall fun n => Const.keeps (h n) g)⟩

theorem mem_ends : a ∈ ends H.consts ↔ IsMorphism a 0 ∧ ∀ {I k}, Good I k → Commute a (H.act k) := by
  rw [isMorphism_zero]
  exact ⟨fun ⟨G, e, c⟩ => ⟨⟨G, e, Const.neutral c⟩, fun g => (keepers_graph e).1 (Const.keeps c g)⟩,
    fun ⟨⟨G, e, n⟩, c⟩ => ⟨G, e, n.1, n.2, fun g => (keepers_graph e).2 (c g)⟩⟩

end Heights

theorem _root_.Maass.First.Kernels.exists_map {R R' : Type} [Ring R] [Ring R'] (ρ : Kernels K R) {A : Subring R} (f : A →+* R')
    (m : ∀ {I k}, Good I k → ρ.act k ∈ A) : ∃ ρ' : Kernels K R', ∀ {I k} (g : Good I k), ρ'.act k = f ⟨_, m g⟩ := by
  obtain ⟨F, e⟩ : ∃ F : R → R', ∀ a (m : a ∈ A), F a = f ⟨a, m⟩ := ⟨_, fun a m => Subtype.val_injective.extend_apply f 0 ⟨a, m⟩⟩
  refine ⟨⟨fun k => F (ρ.act k), ?_, fun g h c => congrArg F (ρ.act_congr g h c), fun g h => ?_, fun g h => ?_⟩, fun g => e _ _⟩
  · rw [ρ.act_one, e _ A.one_mem]; exact f.map_one
  · rw [ρ.act_add g h, e _ (m g), e _ (m h), ← map_add]; exact e _ _
  · rw [ρ.act_comp g h, e _ (m g), e _ (m h), ← map_mul]; exact e _ _

end Maass.HardSubspace₂
