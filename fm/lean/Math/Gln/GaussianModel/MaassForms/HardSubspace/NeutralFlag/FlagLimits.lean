import Gln.GaussianModel.Foundations.Cube.InfinitelyManySites.OperatorLimits
import Gln.GaussianModel.Foundations.Flag.Limit
import Gln.GaussianModel.MaassForms.HardSubspace.CompatibleFlags

noncomputable section
namespace Maass.HardSubspace₂.View
open GaussianFoundations GaussianFoundations.Cube.InfiniteSiteLimit Filter Topology Lin.Sub
variable {I ι κ : Type} [Fintype ι] [Finite κ] {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {K : Lin} [Ranked K] {Q : Families L}
  (Λ : UltraOn 𝒰 Q K) {y : ∀ i, GaussianFoundations.Flag ((L i).Sub ι)} (q : ∀ t, Q (y · t))

variable (κ) in
def limits : Flag.Lim (K.Sub κ) (𝒰 : Filter I) fun i => (L i).Sub κ := ⟨fun X a => Q X ∧ Λ.lim X = a, ⟨Q.top, Λ.lim_top⟩,
  fun h h' => ⟨Q.inf h.1 h'.1, by rw [Λ.lim_inf h.1 h'.1, h.2, h'.2]⟩, fun h => h.2 ▸ Λ.tendsto_rk h.1⟩

theorem unifSq {z : ∀ i, GaussianFoundations.Flag ((L i).Sub κ)} {B : ℝ} (h : ∀ i, (z i).LawSupportedIn (.Icc (-B) B)) : Flag.UnifSq 𝒰 z := fun _ e =>
  ⟨B ^ 2, .of_forall fun i => (MeasureTheory.integral_nonpos_of_ae ((h i).mono fun _ m => max_le (sub_nonpos.2 (sq_le_sq' m.1 m.2)) le_rfl)).trans e.le⟩

include q

theorem keeps_limit {a b} (h : HasOperatorLimit Λ a b) {t : ℝ} {Y} (lim : Tendsto (fun s => Λ.lim (y · s)) (𝓝[<] t) (𝓝 Y))
    (k : ∀ i t, ∀ x ∈ y i t, (fun j => a i (x j)) ∈ y i t) : ∀ x ∈ Y, (fun j => b (x j)) ∈ Y := by
  have e {L : Lin} {a} {G : L.Sub _} (g : IsGraph a G) (X : L.Sub ι) : (∀ x ∈ X, (fun j => a (x j)) ∈ X) ↔
      (inter fun j : ι => G.comap (two (.inl j) (.inr j))) ⊓ X.comap .fst ≤ X.comap .snd :=
    ⟨fun h x m => by simp [g _] at m; simpa [m.1] using h _ m.2, fun h x m => by simpa using @h (Sum.elim x fun j => a (x j)) (by simpa [g _] using m)⟩
  obtain ⟨G, p, g, g'⟩ := h
  refine (e g' Y).2 ((isClosed_le (f := fun X : K.Sub ι => _ ⊓ X.comap .fst) (g := (·.comap .snd)) (by fun_prop) (by fun_prop)).mem_of_tendsto lim
    (.of_forall fun s => ?_))
  have q := q s
  have := Λ.lim_mono (by in_families) (by in_families) (.of_forall fun i => (e (g i) _).1 (k i s))
  rw [Λ.lim_inf (by in_families) (by in_families), Λ.lim_inter fun _ => Q.comap p] at this
  simpa only [Λ.lim_comap _ p, Λ.lim_comap _ q, Set.mem_ofPred_eq] using this

theorem exists_isFar [Complete K] {T : Letters ι} {B D : ℝ} (top : ∀ i, y i (-B) = ⊤) (bot : ∀ i, y i B = ⊥) (obeys : ∀ i, Obeys T (y i))
    (far : ∀ i, D ≤ displacement (y i) unimodular_swap ^ 2) :
    ∃ z : GaussianFoundations.Flag (K.Sub ι), (∀ t, Tendsto (fun s => Λ.lim (y · s)) (𝓝[<] t) (𝓝 (z t))) ∧ IsFar T D z := by
  have s i : (y i).LawSupportedIn (.Icc (-B) B) := (Flag.lawSupportedIn_Icc_iff ..).2 ⟨top i, fun t l => bot_unique (bot i ▸ (y i).antitone l.le)⟩
  have h := (limits ι Λ).tame (fun t => ⟨q t, rfl⟩) (unifSq s)
  refine ⟨_, Flag.tendsto_reg h, ⟨B + 1, top_unique ?_, bot_unique ?_⟩, fun p m t => ?_, ?_⟩
  · simpa [top] using (Flag.near_reg h (by linarith : -(B + 1) < -B)).2
  · simpa [bot] using Flag.reg_le h (lt_add_one B)
  · have e {L : Lin} (X Y : L.Sub ι) : (∀ x ∈ X, (fun i => ∑ j, p.1 i j • x j) ∈ Y) ↔ X.map (.of fun x i => ∑ j, p.1 i j • x j) ≤ Y := by
      simp [SetLike.le_def]
    refine (e ..).2 (ge_of_tendsto (Flag.tendsto_reg h _) (eventually_nhdsWithin_of_forall fun u (l : u < _) => ?_))
    refine (Lin.Sub.map_mono _ (Flag.reg_le h (add_lt_of_lt_sub_right l))).trans ?_
    rw [← Λ.lim_map _ (q _)]
    exact Λ.lim_mono (Q.map (q _)) (q u) (.of_forall fun i => (e ..).1 (by simpa using obeys i p m (u + p.2)))
  have a : (limits (ι × ι) Λ).Tends (fun i => (y i).map (repeats ι)) ((Flag.reg _ h).map (repeats ι)) :=
    ⟨fun t => repeats ι (Λ.lim (y · t)), fun t => ⟨Q.right (q t), Λ.lim_right (q t)⟩, fun _ _ l => (Flag.near_reg h l).imp (repeats ι).mono (repeats ι).mono⟩
  have b : (limits (ι × ι) Λ).Tends (fun i => ((y i).map (repeats ι)).map unimodular_swap.map) (((Flag.reg _ h).map (repeats ι)).map unimodular_swap.map) :=
    let ⟨Y, r, n⟩ := a
    ⟨fun t => unimodular_swap.map (Y t), fun t => ⟨Q.map (r t).1, (Λ.lim_map _ (r t).1).trans (congrArg _ (r t).2)⟩,
      fun _ _ l => (n l).imp (Lin.Sub.map_mono _) (Lin.Sub.map_mono _)⟩
  have U := unifSq (𝒰 := 𝒰) fun i => (s i).map (repeats ι)
  have V := unifSq (𝒰 := 𝒰) fun i => ((s i).map (repeats ι)).map unimodular_swap.map
  simp only [displacement, div_pow, Flag.d2_sq] at far ⊢
  exact ge_of_tendsto' (((((a.norm U).pow 2).sub ((a.pair b U V).const_mul 2)).add ((b.norm V).pow 2)).div_const _) far

end Maass.HardSubspace₂.View
