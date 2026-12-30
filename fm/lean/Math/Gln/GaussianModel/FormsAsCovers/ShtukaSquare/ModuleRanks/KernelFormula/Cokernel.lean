import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.DirectImages
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.ThickModules

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula.Push
open GaussianFoundations GaussianFoundations.Laurent Grand Diagonal Submodule
open scoped ENNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {R 𝔾 ℒ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {S : Square L n}
  {Φ : ℚ × ℚ → ℚ × ℚ → S.R → R} {U : Set (Label n)} {t T τ : ℚ} {C : ℝ} {Y : Geometry R} {c : ℝ≥0∞} {𝓢 : Graded (ℚ × ℚ) S.R} {N : ThickModuleData Y.toSpace}
  (h : Push Φ Y c τ 𝓢) (maps : 𝓢.Maps N.𝓡 Prod.snd Φ)
include maps

theorem has {p} (m : p ∈ 𝓢.all) : N.Has p.1.2 (mat Φ t p) := fun a e => by
  simpa [Rat.cast_injective e] using! maps.mem (a := (t - p.1.1, 0)) (b := (t, p.1.2)) (s := p.2) (by simpa using! m)

include h

theorem knows {𝔞} (sub : 𝔞 ⊆ 𝓢.all) (count : 𝔞.Countable) : N.Knows (modulo Φ t 𝔞) := ⟨h.isGens sub count, fun p m => by
  obtain e | ⟨q, m, e⟩ := m <;> obtain ⟨a, b⟩ := Prod.mk.inj e
  · exact Set.mem_of_eq_of_mem (s := N.𝓡.sec p.1) b (sub_mem (Rat.cast_eq_zero.1 a ▸ N.𝓡.one_mem) (has (p := (0, 1)) maps 𝓢.one_mem (by simpa using a)))
  · exact Set.mem_of_eq_of_mem (s := N.𝓡.sec p.1) b.symm (has maps (sub m) a.symm)⟩

theorem cl_le_cut (sub : basis S U ⊆ 𝓢.all) :
    N.cl (rel Φ t U) T ≤ (N.G.closure (((N.M.box Φ).cut (S.eqs 𝓢 U)).bot (t, T))).comap ((N.M.box Φ).act (t, T) (t, T) 1) := by
  have one : mat Φ t (0, 1) ∈ N.𝓡.sec (T - T) := has maps 𝓢.one_mem (by simp)
  change _ ≤ Submodule.comap (N.M.act T T (Φ (t, T) (t, T) 1)) _
  rw [h.mat_eq (p := (0, 1)) 𝓢.one_mem (sub_self _)]
  refine (N.G.closed_closure _).comap _ (ThickModuleData.cl_le (fun _ m => N.G.le_closure _ (mem_sup_left (N.thick.bot one _ m))) fun a _ _ m e =>
    N.G.eq_zero (map_le_iff_le_comap.1 ?_))
  obtain ⟨⟨⟩⟩ | ⟨p, m, ⟨⟩⟩ := m
  · obtain rfl : a = T := by simpa using e
    rw [ThickModuleData.map_im one (sub_mem (N.𝓡.one_mem' _) one)]; simp [mul_sub, h.one_mat (p := (0, 1)) 𝓢.one_mem, ThickModuleData.im, N.thick.zero]
  rw [ThickModuleData.map_im one ((has maps (sub m)).mem e), h.one_mat (sub m), ← h.mat_eq (b := (t, T)) (sub m) (sub_sub_cancel ..)]
  obtain rfl : a = T - p.1.2 := eq_sub_of_add_eq (mod_cast e)
  exact le_trans (le_sup_of_le_right (le_iSup₂_of_le p ⟨sub m, (basis_subset m).2⟩ le_rfl)) (N.G.le_closure _)

variable (nice : Nice 𝔾 Y C) (le : t ≤ τ)
include nice le

theorem cut_le_cl (sub : basis S U ⊆ 𝓢.all) : ((N.M.box Φ).cut (S.eqs 𝓢 U)).bot (t, T) ≤ N.cl (rel Φ t U) T := sup_le ThickModuleData.bot_le_cl <| iSup₂_le fun p m => by
  change N.im (Φ ((t, T) - p.1) (t, T) p.2) (T - p.1.2) T ≤ _
  rw [h.mat_eq m.1 (sub_sub_cancel ..)]
  refine (ThickModuleData.im_le (I := modulo Φ t {p}) (.inr ⟨p, rfl, rfl⟩)).trans (N.G.closed_closure _ (nonpos_iff_eq_zero.1
    ((ThickModuleData.excess_le_mul_sum (h.knows maps (Set.singleton_subset_iff.2 m.1) (Set.countable_singleton p)) (h.knows maps sub basis_countable)).trans ?_)))
  refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ => le_cl.1 ((Y.G.le_closure _).trans (cl_le ?_)))).le
  exact Set.forall_mem_insert.2 ⟨(h.isGens sub).secs (.inl rfl), Set.forall_mem_image.2 fun _ e => e ▸ h.eqn_mem nice sub le m⟩

theorem len_cut (sub : basis S U ⊆ 𝓢.all) : ((N.M.box Φ).cut (S.eqs 𝓢 U)).len N.G (t, T) = N.quo (rel Φ t U) T := by
  have one := maps.mem (𝓢.one_mem' (t, T))
  refine le_antisymm (le_trans ?_ (N.G.anti_right (h.cl_le_cut maps sub))) (le_trans ?_ (N.G.anti_right (h.cut_le_cl maps nice le sub)))
  · erw [← N.G.map_left, ThickModuleData.map_part one, N.G.closure_right]; rfl
  refine (N.G.mono_left ?_).trans (N.G.sup_self ..).le
  rintro _ ⟨ξ, m, rfl⟩
  refine mem_sup.2 ⟨_, ⟨ξ, m, rfl⟩, _, ThickModuleData.im_le (.inl rfl) (add_zero _) ⟨ξ, m, rfl⟩, ?_⟩
  rw [← h.mat_eq (p := (0, 1)) 𝓢.one_mem (sub_self (t, T)), N.thick.map_sub (N.𝓡.one_mem' T) one]; exact add_sub_cancel ..

variable {Ω : ℒ → Type} [∀ l, Fintype (Ω l)] {U : ∀ l, Ω l → Set (Label n)} (sub : ∀ l i, basis S (U l i) ⊆ 𝓢.all)
include sub

omit [∀ l, Fintype (Ω l)] in
theorem kernel_le (l) (i : Ω l) : ⨅ i, ((N.M.box Φ).cut (S.eqs 𝓢 (U l i))).bot (t, T) ≤ N.M.bot T ⊔ N.M.top T ⊓ ⨅ i, N.cl (rel Φ t (U l i)) T := by
  rw [← sup_inf_assoc_of_le _ (le_iInf fun _ => ThickModuleData.bot_le_cl)]
  have laws := N.thick.pull maps
  exact le_inf (iInf_le_of_le i (sup_le_sup_left ((laws.ideal_le (Set.sep_subset ..)).trans laws.part_le) _)) (iInf_mono fun i => h.cut_le_cl maps nice le (sub l i))

omit nice le in
theorem le_kernel (F) : N.G ((N.M.box Φ).part (t, T) ⊓ F) (⨆ l, ⨅ i, ((N.M.box Φ).cut (S.eqs 𝓢 (U l i))).bot (t, T)) ≤
    N.G (N.M.part T ⊓ F) (⨆ l, ⨅ i, N.cl (rel Φ t (U l i)) T) := by
  rw [← N.G.closure_right]
  refine (N.G.map_le ((N.M.box Φ).act (t, T) (t, T) 1) ..).trans' (N.G.mono (fun ξ m => ?_) ?_)
  · obtain ⟨η, y, e⟩ := id m.1
    exact ⟨ξ, ⟨e ▸ N.thick.mem_part (maps.mem (𝓢.one_mem' (t, T))) y, m.2⟩, (N.thick.pull maps).eq_of_part m.1⟩
  rw [N.G.le_closure_iff, Submodule.map_iSup, N.G.iSup_eq_zero]
  refine fun l => nonpos_iff_eq_zero.1 ((N.G.anti_right (le_iSup _ l)).trans ((N.G.iInf_le_sum ..).trans (Finset.sum_eq_zero fun i _ => ?_).le))
  exact N.G.le_closure_iff.1 (map_le_iff_le_comap.2 (iInf_le_of_le i (h.cl_le_cut maps (sub l i))))

end FormsAsCovers.Blur.ModuleRanks.Formula.Push
