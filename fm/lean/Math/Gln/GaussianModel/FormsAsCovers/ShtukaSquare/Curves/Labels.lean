import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Composition
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open scoped Pointwise
variable {E : Type} [VField E] {η δ r M M' : ℝ} {Λ Λ' : E} {n : ℕ} [NeZero n] {α α' : Profile (FarGroup n)} {W : ℝ} {B B' U : Set (V n)}

theorem exists_fresh {S T R : Set Site} (s : S.Countable) (t : T.Countable) (r : R.Countable) (d : Disjoint S T) :
    ∃ g : 𝔖, (∀ x ∈ S, g x = x) ∧ Disjoint T (g '' R) := by
  classical
  have := (s.union r).to_subtype
  obtain ⟨u, i, new⟩ := Site.exists_new ↥(S ∪ R) (s.union t)
  obtain ⟨g, e⟩ := Site.exists_perm (u := fun x : ↥(S ∪ R) => x.1) (v := fun x => if x.1 ∈ S then x.1 else u x) fun a b => by
    have := new a; have := new b; have := @i a b; grind
  exact ⟨g, fun x m => by simpa [m] using e ⟨x, .inl m⟩, disjoint_right.2 (forall_mem_image.2 fun x m => by
    rw [e ⟨x, .inr m⟩]; split_ifs with h; exacts [d.notMem_of_mem_left h, fun k => new _ (.inr k)])⟩

namespace Jets
variable {J : Jets E α W} {J' : Jets E α' W} {g : 𝔖}

def move (J : Jets E α W) (g : 𝔖) : Jets E α W := { J with frame := J.frame.move g, mem := J.line.move_mem J.mem g }

@[simp] theorem move_N : (J.move g).N = perm g J.N := rfl
@[simp] theorem move_K (a) : (J.move g).K a = perm g (J.K a) := rfl
@[simp] theorem move_unit : (J.move g).unit = J.unit := rfl

theorem Full.move (h : J.Full η δ M B) (g) : (J.move g).Full η δ M B := fun Z Λ o l => by
  obtain ⟨Z, rfl⟩ := MulAction.surjective g Z
  obtain ⟨Λ, rfl⟩ := MulAction.surjective g Λ
  have k := h Z Λ (on_iff_lies.2 (by simpa [Jets.move, ← Equiv.image_compl, image_image] using (on_iff_lies.1 o).image g⁻¹))
    ⟨by simpa using l.int, (perm g).le_iff.1 (by simpa using! l.le)⟩
  simpa [share, length_smul] using k

variable [P : Fact (0 < η)]

set_option maxHeartbeats 400000 in
theorem labels {D : Set (V n)} {k l : ℕ} {x y : ℕ → V n} (h : J.Full η (1 / 4) M B) (h' : J'.Full η δ M' B')
    (even : ∀ g, Disjoint J'.frame.sites (J'.move g).frame.sites → J'.Even₂ (J'.move g) η δ M' B') (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (large : J.Large J' η r Λ) (large' : J.Large J' η r Λ') (pr : 0 < r) (err : 9 * r ^ 2 + 4 * δ < 1 / (256 * k))
    (cx : Cells B' U (.range (k + l)) x) (cy : Cells B U (.range (k + l)) y) (hk : M < k * (volume.real U / 2)) (hl : M' < l * volume.real U)
    (cD : IsCompact D) (sub : D ⊆ B')
    (small : ∀ d ∈ D, ∃ w b, ∀ i < k + l, ∀ u ∈ U, ∀ u' ∈ U,
      J.share₂ J' η Λ (w + y i + u) (b + x i + u') + J.share₂ J' η Λ' (w + y i + u) (b + x i + u' + d) ≤ 1 / 32) : volume.real D ≤ 3 * M' := by
  classical
  obtain ⟨S, cS, oS⟩ := exists_lies Λ
  obtain ⟨S', cS', oS'⟩ := exists_lies Λ'
  obtain ⟨g, fix, new⟩ := exists_fresh J.frame.countable ((cS.union J'.frame.countable).mono (sdiff_subset (t := J.frame.sites))) (cS'.union J'.frame.countable) disjoint_sdiff_right
  have own : J'.frame.sites ⊆ (S ∪ J'.frame.sites) \ J.frame.sites := subset_sdiff.2 ⟨subset_union_right, large.disjoint.symm⟩
  have d : Disjoint J'.frame.sites (J'.move g).frame.sites := new.mono own (image_mono subset_union_right)
  have d' : Disjoint J.frame.sites (g '' J'.frame.sites) := disjoint_right.2 (forall_mem_image.2 fun x m i => large.disjoint.notMem_of_mem_right m (g.injective (fix _ i) ▸ i))
  have same {X : (lin E).Sub Unit} (o : On J.frame.sites X) : perm g X = X := (on_iff_lies.1 o).fixed fix
  have copy (a b) : J.share₂ (J'.move g) η (g • Λ') a b = J.share₂ J' η Λ' a b := by
    rw [share₂, share₂, ← length_smul g (a := Λ')]; simp [same (J.on_K a)]
  obtain ⟨I, lat, big, cells⟩ := h.compose (J'' := J'.move g) (Λ' := g • Λ') (U := U) hM large
    ⟨⟨int_smul g large'.int, by simpa [same J.on_N] using (perm g).mono large'.le⟩, d', by rw [← size, size_smul]; simpa using! large'.large⟩ d
    (oS.mono fun x m i => new.notMem_of_mem_left ⟨.inl m, d'.notMem_of_mem_right i⟩ (image_mono subset_union_right i))
    ((oS'.image g).mono (new.mono own (image_mono subset_union_left)).subset_compl_left) pr
  have off : On (J'.frame.sites ∪ (J'.move g).frame.sites)ᶜ J.N := on_mono J.on_N (large.disjoint.union_right d').subset_compl_right
  have pos := J.N_pos
  refine TranslateVolumeLe.fubini (P := {p | J'.share₂ (J'.move g) η I p.1 (p.1 + p.2) ≥ (1 - 9 * r ^ 2 - 2 * δ) * rk J.N})
    (isClosed_le continuous_const ((J'.continuous_share₂ _ I).comp (continuous_fst.prodMk continuous_add))).measurableSet cD hM' (fun e m => ?_)
    ((h' ((J'.move g).N ⊓ J.N) I (Class.inf (On _) (on_mono (J'.move g).on_N d.subset_compl_left) (on_mono off (by simp))) (by rwa [← inf_assoc])).mono sub le_rfl le_rfl) fun b good => ?_
  swap
  · refine (((h'.move g).second d off lat b).shift b).mono sub le_rfl fun e m => ?_
    simp only [mem_ofPred, not_lt, not_le, add_comm e] at good m ⊢
    have a : (1 - 9 * r ^ 2) * (rk (J'.move g).N * rk J.N) ≤ size η I / rk J'.N := (le_div_iff₀ J'.N_pos).2 (by linarith)
    rw [Indep.rk_inf ⟨_, (J'.move g).on_N, on_mono off (by simp)⟩] at good
    have : (1 - 9 * r ^ 2 - δ) * rk J.N ≤ J'.share η I b / rk (J'.move g).N := (le_div_iff₀ (N_pos _)).2 (by linarith)
    linarith
  obtain ⟨w, b, small⟩ := small e m
  obtain ⟨m, few⟩ := even g d _ I off lat e
  obtain low | high := le_or_gt m ((1 - 1 / (256 * k) + δ) * rk J.N)
  · refine few.mono sub le_rfl fun a i => mem_ofPred.2 (lt_abs.2 (.inl ?_))
    simp only [mem_ofPred] at i; linear_combination i + low + rk J.N * err
  exfalso
  let poor (i) := ∃ u ∈ U, rk J.N - J'.share₂ (J'.move g) η I (b + x i + u) (b + x i + u + e) ≤ rk J.N / (256 * k)
  have count := (Finset.range (k + l)).card_filter_add_card_filter_not poor
  rw [Finset.card_range] at count
  obtain many | many : k ≤ ((Finset.range (k + l)).filter poor).card ∨ l ≤ ((Finset.range (k + l)).filter (¬poor ·)).card := by omega
  all_goals
    obtain ⟨s, mem, card⟩ := Finset.exists_subset_card_eq many
    have le := mem.trans (Finset.filter_subset ..)
    replace mem (i) (m : i ∈ s) := (Finset.mem_filter.1 (mem m)).2
  · choose! u mu cheap using mem
    have := cells s y w (fun i => b + x i + u i) (fun i => b + x i + u i + e) (cy.mono le)
      (fun i m z j => by rw [copy]; exact small i (Finset.mem_range.1 (le m)) z j _ (mu i m))
    rw [card] at this; exact hk.not_ge (this cheap)
  refine hl.not_ge (card ▸ few.card_le hM' cx.compact.measurableSet s x b (cx.mono le).sep (cx.mono le).sub fun i j =>
    ENNReal.ofReal_toReal_le.trans (measure_mono fun u mu => ⟨mu, mem_ofPred.2 (lt_abs.2 (.inr ?_))⟩))
  linear_combination high + not_le.1 fun h => mem i j ⟨u, mu, h⟩

end Jets
end FormsAsCovers.Blur.Curves
