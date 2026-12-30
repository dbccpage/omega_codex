import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedLatticeSections
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.ChangeOfBasis

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {N N' M : Space K P} {R : K.Sub (Unit ⊕ Unit)} {θ H Λ : ℝ} {T : Set Site}
  {B C : K.Sub Unit}

structure Rebases (θ : ℝ) (N N' : Space K P) (R : K.Sub (Unit ⊕ Unit)) : Prop where
  valid : N.Valid
  valid' : N'.Valid
  sites : N.sites ⊆ N'.sites
  on_sites : On N'.sites R
  graph : GraphIso R ⊥ N.source ⊥ N'.source
  kernel (z) : N'.kernel z = R.relImage (N.kernel z)
  lo : N'.lat ≤ (sub R).relImage N.lat
  hi : (sub R).relImage (twist θ N.lat) ≤ N'.lat

theorem exists_rebases (n : N.Valid) (s : N.toSample₂.Steady w) (c : T.Countable) (d : Disjoint T N.sites) (p : 0 < θ) (l : 0 ≤ Λ) :
    ∃ N' R, Rebases θ N N' R ∧ Disjoint T N'.sites ∧ N.toSample₂.hullAt w θ Λ ≤ (N'.toSample₂.map red).hull w Λ := by
  have := n.hasLim
  obtain ⟨J, i, t, flat, o⟩ := w.exists_flat θ Λ N.lat N.kernel
  have v : N.lat ≲ J := ⟨θ, t⟩
  have sp : span J = N.source := by simpa using le_antisymm (span.mono i) v.span_le
  have co : core J = ⊥ := core_eq_bot (by within)
  obtain ⟨b, U, u, -, du, ob⟩ := exists_basis_fresh (M := J) (E := N.source) (by simp [freeRk, sp, co]) n.countable c (o _ n.countable n.lies n.kernel_on) n.source_on
  have φ := b.iso.symm
  rw [co, sp] at φ
  have iso := Samp.iso_sampled_relImage φ N.kernel
  have ob : On (N.sites ∪ U) b.rel.relSymm := Class.relSymm _ ob
  have down : (sub b.rel.relSymm).relImage J = N.lat := by simpa [Basis.down] using b.down_self
  refine ⟨⟨N.sites ∪ U, N.source, fun z => b.rel.relSymm.relImage (N.kernel z), N.rank⟩, _, ⟨n, ⟨n.countable.union u, On.inl n.source_on,
    fun z => Class.relImage _ ob (On.inl (n.kernel_on z)), fun z => ?_, n.rank_pos⟩, Set.subset_union_left, ob, φ, fun _ => rfl,
    down.ge.trans (by gcongr), le_trans (by gcongr) down.le⟩, d.union_right du, (s.iso iso).le_hull_fibre fun s q => ?_⟩
  · simpa only [Samp.rank_sampledSystem, n.rank_eq] using (congrFun iso.rank_eq z).symm
  · simpa [Space.toSample₂, w.hullAt_down b] using flat s q

namespace Rebases
variable (h : Rebases θ N N' R)
include h

theorem iso : N.toSample₂.Iso N'.toSample₂ := by
  have := h.valid.hasLim
  simpa only [← h.kernel, Space.toSample₂] using Samp.iso_sampled_relImage h.graph N.kernel

theorem rk_eq (i : C ≤ N.source) : rk (R.relImage C) = rk C := by simp [h.graph.rk_relImage, i]

theorem lat_le (i : C ≤ N.source) : lat (R.relImage C) ≤ (sub R).relImage (lat C) := by
  have k : GraphIso (sub R) ⊥ (sub N.source) ⊥ (sub N'.source) := by simpa using h.graph.hom sub
  rw [show lat C = sub C ⊓ N.lat by rw [Space.lat, lat, lat, ← inf_assoc, inf_of_le_left (sub.mono i)], k.relImage_inf bot_le, ← Hom.map_relImage]
  exact le_inf inf_le_left (le_trans (inf_le_inf_right _ (sub.mono h.graph.relImage_le)) h.lo)

theorem twist_le (i : C ≤ N.source) : twist θ ((sub R).relImage (lat C)) ≤ lat (R.relImage C) := by
  refine le_inf (twist_le_sub.2 ?_) (le_trans ?_ (h.hi.trans inf_le_right))
  · rw [Hom.map_relImage]; gcongr; exact inf_le_left
  · simp only [Hom.map_relImage, twist_sub, Space.lat]; gcongr

theorem vanish_le {A A' : P → K.Sub Unit} (i : C ≤ N.source) (a : ∀ z, R.relImage (A z) ≤ A' z) (z) :
    (sub R).relImage (vanish (lat C) A (fun _ => H + θ) z) ≤ vanish (lat (R.relImage C)) A' (fun _ => H) z := by
  have k : GraphIso (sub R) ⊥ (sub N.source) ⊥ (sub N'.source) := by simpa using h.graph.hom sub
  rw [vanish, vanish, k.relImage_sup (X := twist _ (lat C)) (twist_le_sub.2 (inf_le_left.trans (sub.mono i)))]
  grw [← h.twist_le i, ← a]
  simp [Hom.map_relImage]

theorem le_share (i : C ≤ N.source) (p : 0 < H) :
    H * w.share (fun z => red (N'.kernel z)) (red (R.relImage C)) ≤ w.lenShare (N.vanish fun _ => H + θ) (lat C) := by
  have v : (sub R).relImage (lat C) ≲ lat (R.relImage C) := ⟨θ, h.twist_le i⟩
  have l := h.lat_le i
  have u : lat C ≲ᵤ N.vanish fun _ => H + θ := by within_all
  have u' : (sub R).relImage (lat C) ≲ᵤ fun z => (sub R).relImage (N.vanish (fun _ => H + θ) z) :=
    u.imp fun t k z => by simp only [Hom.map_relImage, twist_sub]; gcongr; exact k z
  grw [w.share_red_le_excMod H, ← w.const_mul, ← w.lenShare_relImage (Y := lat C) h.graph (inf_le_left.trans (sub.mono i)) _ u]
  refine le_trans (le_of_eq (w.congr fun z => ?_)) (w.lenShare_mono (B := vanish (ball 0) N'.kernel fun _ => H) (fun z =>
    (h.vanish_le le_rfl (fun z => (h.kernel z).ge) z).trans (sup_le_sup_right ((twist H).mono inf_le_right) _)) l)
  rw [excMod, mul_div_cancel₀ _ p.ne', vanish_ball, sup_comm]

theorem hullAt_le {Z : Samp K P} (p : 0 < H) (q : 0 ≤ θ) (l : 0 ≤ Λ) : H * (N'.toSample₂ * Z).hullAt w H Λ ≤ (H + θ) * (N.toSample₂ * Z).hullAt w (H + θ) Λ := by
  obtain ⟨M, B, T, t, d, m, b, -, rfl⟩ := Z.exists_off h.valid'.countable
  have := HasLim.of_on t b; have := h.valid.hasLim; have := h.valid'.hasLim
  have r := h.on_sites
  have e : R.relImage (N.source ⊓ M) = N'.source ⊓ M := by simpa [h.graph.relImage_source] using relImage_inf_pow (Z := M) h.graph (by sites) N.source
  have u : lat (N.source ⊓ M) ≲ᵤ vanish (lat (N.source ⊓ M)) (fun z => N.kernel z ⊔ B z) fun _ => H + θ := by within_all
  rw [Space.toSample₂, Space.toSample₂, sampled_mul_of_disjoint d h.valid'.source_on h.valid'.kernel_on m b,
    sampled_mul_of_disjoint (d.mono_left h.sites) h.valid.source_on h.valid.kernel_on m b, Samp.hullAt_sampled, Samp.hullAt_sampled, Weight.hullAt, Weight.hullAt,
    mul_div_cancel₀ _ p.ne', mul_div_cancel₀ _ (by positivity), ← w.lenHull_relImage (M := lat _) h.graph Λ (inf_le_left.trans (sub.mono inf_le_left)) _ u, ← e]
  refine w.lenHull_mono le_rfl (h.lat_le inf_le_left) (h.vanish_le inf_le_left fun z => ?_)
    (u.imp fun t k z => by simp only [Hom.map_relImage, twist_sub]; gcongr; exact k z)
  rw [Points.Balance.relImage_sup_indep h.graph (On.compl r d.symm) (On.compl (On.mono (h.valid.kernel_on z) h.sites) d.symm) (b z), h.kernel]
  exact sup_le_sup_left inf_le_right _

end Rebases
end RankTwoForms.Heights.ExactFrameFilter
