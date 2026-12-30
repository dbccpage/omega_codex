import Gln.GaussianModel.Foundations.Lines.Isomorphisms.ApproximateMaps
import Gln.GaussianModel.Foundations.Ultralimits.Main
import Gln.GaussianModel.Foundations.Statement.LinesOfPrimes

noncomputable section
namespace GaussianFoundations.Lines.Isom
open Space.Sub Galois Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {E F : Space Ω} {α : Type}

omit [Complete Ω] in
theorem _root_.GaussianFoundations.Lines.IsUltrapower.rich {Ω' : Lin} [Tensor Ω'] {j : SitedFieldEmbedding Ω Ω'} (h : IsUltrapower j) (r : (⊤ : SubField Ω).Rich) :
    (⊤ : SubField Ω').Rich := by
  obtain ⟨Λ, _, -⟩ := h
  refine ⟨fun ι _ _ => let ⟨_, p, _⟩ := r.packings ι; ⟨_, p.hom j.toHom, trivial⟩, fun g R c f ι _ X _ ε pos => ?_⟩
  obtain ⟨X, rfl⟩ := Λ.surjective X
  choose Θ _ o p d using fun n => r.swaps g R c f (X := X n) trivial _ (half_pos pos)
  refine ⟨Λ.lim Θ, trivial, Λ.on_lim trivial (.of_forall o), ?_, lt_of_le_of_lt ?_ (half_lt_self pos)⟩
  · exact ⟨⟨Λ.lim fun n => packBase (Θ n), by simpa using Λ.lim_congr (.of_forall (p · |>.packs.map_fst))⟩,
      by simpa using Λ.lim_congr (.of_forall (p · |>.target)), by simpa using Λ.lim_congr (.of_forall (p · |>.functional)),
      by simpa using Λ.lim_congr (.of_forall (p · |>.injective))⟩
  · simpa [turn, pack, packAlong] using le_of_tendsto' (Λ.tendsto_dist _ _) (d · |>.le)

theorem exists_ultralimit (Γ : ℕ → E.Sub) : ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (Δ : (E.map j).Sub), IsUltrapower j ∧
    (∀ X, (∀ ε > 0, ∀ᶠ n in atTop, (Γ n ⊓ X).rank ≤ .ofReal ε) → Disjoint Δ (X.map j)) ∧
      ∀ X Y : E.Sub, Y.IsSpace → (∀ ε > 0, ∀ᶠ n in atTop, X.excess (Γ n ⊔ Y) ≤ .ofReal ε) → X.map j ≤ Δ ⊔ Y.map j := by
  obtain ⟨Ω', _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) fun _ => Ω
  have := Λ.complete
  obtain ⟨j, u, e⟩ : ∃ j : SitedFieldEmbedding Ω Ω', IsUltrapower j ∧ ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), j X = Λ.lim fun _ => X :=
    ⟨⟨Λ.diag, by simp⟩, ⟨Λ, ‹_›, rfl⟩, fun _ => rfl⟩
  obtain ⟨Δ, v⟩ := Ind.exists_parts (Ω := Ω') (I := E.I) (fun f => Λ.lim fun n => (Γ n).1.part f) (by simp [Ind.part_comp])
  have key {X Y : ℕ → E.Sub} (h : ∀ ε > 0, ∀ᶠ n in atTop, (X n).excess (Y n) ≤ .ofReal ε) (s) :
      Λ.lim (fun n => (X n).1.on s) ≤ Λ.lim fun n => (Y n).1.on s :=
    Λ.lim_le_iff.2 <| Tendsto.mono_left (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (h ε p).mono fun n l => by
      simpa [abs_of_nonneg, p.le] using (Ind.ofReal_excess_part_le_excess _ _ (Subtype.val : s → _)).trans l) Nat.hyperfilter_le_atTop
  refine ⟨Ω', inferInstance, inferInstance, j, ⟨Δ, Ind.le_iff.2 fun s => ?_, Ind.le_iff.2 fun s => ?_⟩, u, fun X h => disjoint_iff_inf_le.2 ?_, fun X Y y h => ?_⟩
  · exact ((E.bot.part_map ..).trans (e _)).trans_le ((Λ.lim_mono (.of_forall fun n => Ind.part_mono (Γ n).2.1 _)).trans (v _).ge)
  · exact (v _).trans_le ((Λ.lim_mono (.of_forall fun n => Ind.part_mono (Γ n).2.2 _)).trans ((E.top.part_map ..).trans (e _)).ge)
  · suffices Δ ⊓ X.1.map j.toEmb ≤ E.bot.map j.toEmb by rwa [← val_map] at this
    exact Ind.le_iff.2 fun s => by simpa [Ind.on, v, e] using key (Y := fun _ => ⊥) h s
  · suffices X.1.map j.toEmb ≤ Δ ⊔ Y.1.map j.toEmb by rwa [← val_map, ← val_map] at this
    refine (Ind.iSup_of _).ge.trans (iSup_le fun s => ?_)
    obtain ⟨t, l, fit⟩ := ((eventually_ge_atTop s).and (eventually_fits y)).exists
    refine (Ind.monotone_of _ l).trans (Ind.of_le_iff.2 (le_trans ?_ (sup_le (Ind.part_mono le_sup_left _) (Ind.part_mono le_sup_right _))))
    simpa [Ind.on, v, e] using (key h t).trans (Λ.lim_mono (.of_forall fun n => fit.part_sup (Γ n)))

theorem exists_injection [Countable α] {X : α → E.Sub} {Y : α → F.Sub} (x : ∀ a, (X a).IsSpace) (y : ∀ a, (Y a).IsSpace)
    (h : ∀ s : Finset α, ∀ ε > 0, Covers ε (fun a : s => Y a) fun a => X a) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (Δ : ((E.sum F).map j).Sub),
      IsUltrapower j ∧ Disjoint Δ ((inl ⊤).map j) ∧ ∀ a, (X a).inl.map j ≤ Δ ⊔ (Y a).inr.map j := by
  obtain ⟨s, t⟩ := exists_seq_tendsto (atTop : Filter (Finset α))
  choose Γ b l using fun n : ℕ => (h (s n) (1 / (n + 1)) (by positivity)).exists_graph fun _ => x _
  obtain ⟨Ω', _, _, j, Δ, ultra, d, k⟩ := exists_ultralimit Γ
  have small {ε : ℝ} (p : 0 < ε) := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun _ => ENNReal.ofReal_le_ofReal
  refine ⟨Ω', inferInstance, inferInstance, j, Δ, ultra, d _ fun ε p => (small p).mono fun n => (b n).trans, fun a => k _ _ ?_ fun ε p => ?_⟩
  · obtain ⟨u, fit⟩ := isSpace_iff.1 (y a)
    refine isSpace_iff.2 ⟨u.map (@Function.Embedding.inr E.I _), sup_le le_sup_left (inf_le_of_left_le ((Ind.push_mono _ fit).trans ?_))⟩
    rw [Ind.push_sup, Ind.push_of]
    have := Ind.of_comp Subtype.val (fun i : u => (⟨_, u.mem_map_of_mem _ i.2⟩ : u.map (@Function.Embedding.inr E.I _))) (⊤ : Ω.Sub u)
    exact sup_le_sup le_sup_right (this.trans_le (Ind.of_mono _ le_top))
  · filter_upwards [small p, t.eventually (Flag.eventually_mem_finset a)] with n e m using (l n ⟨a, m⟩).trans e

end GaussianFoundations.Lines.Isom
