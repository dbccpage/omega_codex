import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.FractionConstruction

noncomputable section
namespace SteinbergForms.Filling.Stage
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {y : Bop K} {θ Θ ε δ μ μ' ρ : ℝ} {R S W Z Ω : Set Site} {X X' : Type} {J t q : X → Bop K}
  {J' t' q' : X' → Bop K} {g : Equiv.Perm Site} {l : BlockJetReading K X} {m : BlockJetReading K X'}

def Exchanges (Z : Set Site) (g : Equiv.Perm Site) (t : X → Bop K) (δ η Θ : ℝ) (l : BlockJetReading K X) (q : X → Bop K) (m : BlockJetReading K X') (q' : X' → Bop K) : Prop :=
  ∃ p b, Fills Z l.block δ η p ∧ Deep 0 b ∧ ∀ u w, Deep 0 u → Deep 0 w → l.times (g • q ·) * u = (mix l.block fun j => g • t (l.pt j)) * p * w →
    Deep Θ (m.times (g • q' ·) * g • u - b * g • w)

abbrev BlockJetReading.mul (l : BlockJetReading K X) (y : Bop K) : BlockJetReading K X := { l with jets := l.jets * y }

theorem BlockJetReading.Valid.mul (h : l.Valid S Z ρ) (o : y.On Zᶜ) (d : Deep 0 y) : (l.mul y).Valid S Z ρ :=
  ⟨h.toBlocks, h.rank, h.off.mul o, h.int.mul d, by rw [← mul_assoc, h.eq]⟩

namespace FractionConstructionData
variable (κ : FractionConstructionData S Z g J t μ δ ε)
include κ

theorem cells (h : l.Cells Z J q) : l.Cells S (g • J ·) (g • q ·) :=
  ⟨fun j => κ.off_copy (h.off j), fun j => (h.deep j).perm g, fun j => by rw [← smul_mul', h.mul]⟩

theorem cells_cut (h : l.Cells Z J q) : l.Cells S (κ.cut * g • J ·) (κ.cut * g • q ·) :=
  ⟨fun j => κ.off_cut.mul (κ.off_copy (h.off j)), fun j => κ.proj_cut.deep.mul ((h.deep j).perm g), fun j => by rw [κ.cut_mul (κ.off (κ.on_jets _)), h.mul]⟩

theorem valid (h : l.Valid S Z ρ) : l.Valid S κ.sites ρ := { h with off := h.off.mono (compl_subset_compl.2 κ.subset) }
theorem rank_le (x) : (g • J x).rank ≤ κ.unit.rank := by simpa [κ.rank_unit] using κ.rank_jets x

theorem times_cut (h : l.Valid S Z ρ) (c : l.Cells Z J q) (o : κ.Free y) (θ) :
    (l.times (κ.cut * g • q ·) * y).len θ = κ.cut.rank * (l.times (g • q ·) * y).len θ := by
  rw [BlockJetReading.times, ← h.mul_mix κ.off_cut, mul_assoc κ.cut, mul_assoc κ.cut]
  exact κ.len_cut (((On.sum fun j _ => (κ.free (κ.off (h.on j))).mul (κ.free_copy (c.off j))).mul (κ.free h.off)).mul o) θ

section
variable (v : l.Valid S Z ρ) (w : m.Valid S Z ρ) (c : l.Cells Z J q) (pθ : 0 ≤ θ) (le : θ + 2 * δ ≤ Θ) (pe : 0 ≤ ε) (small : δ ≤ ε * Θ)
include v w c pθ le pe small

theorem len_le (h : Exchanges Z g t δ (ε * ρ) Θ l q m q') (d : ∀ j, Deep 0 (q' (m.pt j))) (i : Deep 0 y) :
    (m.times (g • q' ·) * g • y).len θ ≤ (l.times (g • q ·) * y).len θ + μ * (4 * ε * Θ * ρ) := by
  obtain ⟨p, b, f, db, h⟩ := h
  have := κ.plain.len_le_times κ.rank_le (κ.disjoint.mono_right κ.subset) (κ.valid v) pθ le pe small (κ.right.mono κ.subset)
    { f with off := f.off.mono (compl_subset_compl.2 κ.subset) } (κ.cells c) (((w.deep fun j => (d j).perm g).mul w.int).perm g) (db.perm g)
    (fun u w x y e => ((h u w x y e).perm g).of_eq (by simp only [smul_sub, smul_mul', κ.copy_copy])) i
  rwa [← len_perm g, smul_mul', κ.copy_copy, κ.rank_unit] at this

theorem le_total (κ' : FractionConstructionData S Z g J' t' μ' δ ε) (h : Exchanges Z g t δ (ε * ρ) Θ l q m t') (pure : l.jets.On S) (o : y.On Zᶜ) (i : Deep 0 y) :
    μ' * (m.jets * y).len θ ≤ l.total θ (q · * y) + (4 * μ + 2 * μ') * (ε * Θ * ρ) := by
  have A := κ'.plain.le_len_times κ'.rank_le (κ.disjoint.mono_right κ'.subset) (κ'.valid w) pθ le pe small (o.mono (compl_subset_compl.2 κ'.subset)) i
  have B := κ.len_le v w c pθ le pe small h (fun j => by simpa [Deep] using κ'.plain.deep_frame (m.pt j)) (i.perm g)
  have C := v.len_le (fun j => κ.off_copy ((c.off j).mul o)) v.int θ
  rw [κ.copy_copy, BlockJetReading.times.eq_1 l, (pure.commute (κ.off_copy o) disjoint_compl_right).right_comm, mix_mul _ _ (g • y)] at B
  simp only [← smul_mul', len_perm] at B C; rw [κ'.rank_unit] at A
  rw [BlockJetReading.total, total]; linarith

end

theorem exists_sample {A B : Type} [Fintype A] [Finite B] {θ : A → ℝ} {q e : A → X → Bop K} {l m : A → BlockJetReading K X} {θ' : B → ℝ} {q' : B → X → Bop K}
    {l' : B → BlockJetReading K X} {p : B → Bop K} {N : ℕ} {η : ℝ} (cW : W.Countable) (sW : S ∪ Z ⊆ W) (room : (Ω \ W).Infinite)
    (oW : ∀ a, (l a).jets.On W ∧ ∀ x, (q a x).On W ∧ (e a x).On W) (oW' : ∀ b x, (q' b x).On W)
    (h : ∀ a, (l a).Valid S Z ρ ∧ (l a).Cells Z J (e a) ∧ (m a).Valid S Z ρ ∧ (m a).Cells Z J (q a) ∧ (m a).jets.On S ∧
      (∑ j, (m a).block j).rank - (m a).jets.count δ ≤ ε * ρ ∧ ∀ y : Bop K, y.On Zᶜ → Deep 0 y →
        ((m a).times (g • q a ·) * g • y).len (θ a) ≤ ((l a).times (g • e a ·) * y).len (θ a) + μ * (4 * ε * Θ * ρ))
    (h' : ∀ b, (l' b).Valid S Z ρ ∧ (l' b).Cells Z J (q' b) ∧ Deep 0 (p b) ∧ ∀ y : Bop K, y.On Zᶜ → Deep 0 y →
      μ * (p b * y).len (θ' b) ≤ (l' b).total (θ' b) (q' b · * y) + μ * (6 * ε * Θ * ρ))
    (hθ : ∀ a, 0 < θ a ∧ θ a + δ ≤ Θ) (hθ' : ∀ b, 0 < θ' b ∧ θ' b + δ ≤ Θ) (big : Fintype.card A * (1 + ε) < N * η) (lN : N ≤ κ.size) (pe : 0 < ε)
    (pρ : 0 < ρ) (pΘ : 0 < Θ) (small : δ ≤ ε * Θ) : ∃ (v : Bop K) (s : Fin N → Bop K), (v.On Sᶜ ∧ v.On (W ∪ Ω) ∧ Deep 0 v) ∧
      (∀ i, (s i).On (Z ∪ Ω \ W) ∧ Deep 0 (s i)) ∧ (∀ b, (p b).len (θ' b) ≤ (l' b).total (θ' b) (fun x => κ.frac v x (q' b x)) + (η + 8 * ε) * Θ * ρ) ∧
      ∀ a, (m a).total (θ a) (fun x => κ.frac v x (q a x)) ≤
        len (Finset.univ.sup fun i => ((l a).times fun x => κ.frac (s i) x (e a x)).lattice) (ball (θ a)) + 9 * ε * Θ * ρ := by
  have pc := κ.cut.rank_nonneg
  obtain ⟨v, s, ⟨ov, dv, -⟩, os, lo, hi⟩ := κ.small.exists_sample (c := (g • ·)) (q := fun a x => κ.cut * g • q a x) (e := fun a x => κ.cut * g • e a x)
    (q' := fun b x => κ.cut * g • q' b x) (l := l) (m := m) (l' := l') (p := p) κ.on_copies (κ.rank_cut ▸ κ.size_mul)
    (fun x => by grw [κ.on_cut.rank_mul (κ.plain.on_jets x) disjoint_sdiff_left, rank_perm, κ.rank_jets, rank_cut]) κ.disjoint κ.left κ.right cW
    (fun y o d => ⟨κ.off_copy o, d.perm g⟩)
    (fun a => let ⟨v, c, w, d, o, f, k⟩ := h a; ⟨v, κ.cells_cut c, w, κ.cells_cut d, o, f, fun y o i => by
      grw [κ.times_cut v c (κ.free o), κ.times_cut w d (κ.free_copy o), k y o i, rank_cut, mul_add, mul_assoc _ μ]⟩)
    (fun b => let ⟨v, c, d, k⟩ := h' b; ⟨v, κ.cells_cut c, d, fun y o i => by
      grw [rank_cut, mul_assoc, k y o i, mul_add, mul_assoc _ μ]
      simp only [BlockJetReading.total, total, mul_assoc κ.cut, ← smul_mul', fun j => κ.len_cut (κ.free_copy ((c.off j).mul o)), len_perm, Finset.mul_sum,
        mul_left_comm κ.cut.rank, le_rfl]⟩) hθ hθ' big lN pe pρ pΘ small
  choose T cT oT using fun j : Option (Fin N) => (j.elim v s).exists_on
  obtain ⟨f, fix, into⟩ := Limit.exists_perm_into cW (countable_iUnion cT) room
  have o (j) : (f • Option.elim j v s).On (W ∪ Ω) :=
    (((oT j).mono (subset_iUnion T j)).perm f).mono (into.trans (union_subset_union_left _ inter_subset_right))
  have off {a : Bop K} {P} (o : a.On Pᶜ) (l : P ⊆ W) : (f • a).On Pᶜ := by
    simpa [image_compl_eq f.bijective, Site.image_of_fix fun s m => fix s (l m)] using o.perm f
  have eq {a : Bop K} (o : a.On W) (v x) : κ.frac (f • v) x a = f • κ.frac v x a := (κ.perm_frac (fun s m => fix s (sW (.inr m)))
    ((o.perm g).fixed (forall_mem_image.2 fun s m => fix _ <| by_contra fun n =>
      n ((κ.fix s (fun k => n (sW (.inr (κ.maps s k)))) fun k => n (sW (.inl k))).symm ▸ m))) v x).symm
  refine ⟨f • v, (f • s ·), ⟨off ov (subset_union_left.trans sW), o none, dv.perm f⟩, fun i => ⟨?_, (os i).2.1.perm f⟩, fun b => ?_, fun a => ?_⟩
  · have x := off (os i).1 (sdiff_subset.trans (union_subset subset_rfl (subset_union_left.trans sW)))
    have y : (f • s i).On (W ∪ Ω) := o (some i)
    beta_reduce; generalize f • s i = z at x y; clear * - x y; sites
  · simp only [BlockJetReading.total, total, fun x => eq (oW' b x), len_perm]; exact lo b
  · have k (i) : ((l a).times fun x => κ.frac (f • s i) x (e a x)) = f • (l a).times fun x => κ.frac (s i) x (e a x) := by
      simp [BlockJetReading.times, mix, Finset.smul_sum, fun x => eq ((oW a).2 x).2, (oW a).1.fixed fix, fun j => (((h a).1.on j).mono (subset_union_left.trans sW)).fixed fix]
    have := len_move f (Finset.univ.sup fun i => ((l a).times fun x => κ.frac (s i) x (e a x)).lattice) (ball (θ a))
    simp only [BlockJetReading.total, total, fun x => eq ((oW a).2 x).1, len_perm, k, lattice_perm]
    simp only [Hom.map_finsetSup, move_ball] at this
    rw [this]; exact hi a

end FractionConstructionData
end SteinbergForms.Filling.Stage
