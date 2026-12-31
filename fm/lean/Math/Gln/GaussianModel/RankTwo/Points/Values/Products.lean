import Gln.GaussianModel.RankTwo.GenericSurface.Basic
import Gln.GaussianModel.RankTwo.Points.Values.Amplification
import Gln.GaussianModel.RankTwo.Points.Values.PointReplacement
import Gln.GaussianModel.RankTwo.Points.Values.ExistenceUniqueness

noncomputable section
namespace RankTwoForms.Points.Stable
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Lin.Sub Filter Topology Finset Equiv

variable {Ω L L' : Lin} [Tensor Ω] [Tensor L] [Tensor L'] (S : GenericSurface Ω) {P α : Type} [Fintype α] {k n : ℕ}

theorem exists_places : ∃ g : ℕ → Perm Site, Pairwise fun a b => Disjoint (g a '' S.sites) (g b '' S.sites) :=
  (exists_copies ℕ Set.countable_empty S.countable Set.countable_empty (by simp)).imp fun _ h => h.1.pairwise

def place (i : Fin k) : Perm Site := (exists_places S).choose i

def prodKer (u : Fin k → Member) (x : Member → L.Sub Unit) : L.Sub Unit := univ.sup fun i => perm (place S i) (x (u i))

def sumMat (α : Type) [Fintype α] : Mat (Σ _ : α, Unit) Unit := .of fun x _ => ∑ a, x ⟨a, ()⟩

omit [Tensor L] in
theorem sup_eq_map_sum (X : α → L.Sub Unit) : univ.sup X = (Lin.Sub.sigma X).map (sumMat α) := by
  ext x; simp only [mem_finsetSup, Lin.Sub.mem_map, Lin.Sub.mem_sigma, sumMat, Mat.of_app]
  exact ⟨fun ⟨y, m, e⟩ => ⟨fun a => y a.1 a.2, m, by ext; simp [← e]⟩, fun ⟨y, m, e⟩ => ⟨_, m, by ext; simp [← e]⟩⟩

theorem prodKer_eq (u : Fin k → Member) (x : Member → L.Sub Unit) : prodKer S u x = (blockOf x (place S) u).map (sumMat _) := sup_eq_map_sum _

theorem map_prodKer (σ : SitedFieldEmbedding L L') (u : Fin k → Member) (x) : σ (prodKer S u x) = prodKer S u fun m => σ (x m) := by simp [prodKer_eq]

theorem on_others {s : Finset (Fin k)} {i} (h : i ∉ s) {X : Fin k → L.Sub Unit} (o : ∀ j, On S.sites (X j)) :
    On (place S i '' S.sites)ᶜ (s.sup fun j => perm (place S j) (X j)) :=
  Class.finsetSup _ fun j m => On.compl (On.image (o j) _) ((exists_places S).choose_spec fun e => h (Fin.ext e ▸ m))

theorem sample_values_lemma2 (u : Fin k → Member) {x : P → Member → L.Sub Unit} (o : ∀ z m, On S.sites (x z m)) :
    (sampledSystem₂ ⊤ fun z => prodKer S u (x z)) = ∏ i, sampledSystem₂ ⊤ (x · (u i)) := by
  have (m : Member) : HasLim (x · m) := .of_on S.countable (o · m)
  unfold prodKer
  induction (univ : Finset (Fin k)) using Finset.cons_induction with
  | empty => rfl
  | cons i s h ih =>
    rw [prod_cons, ← ih, ← sampled_perm (place S i) ⊤ (x · (u i)), (perm _).map_top,
      sampledSystem_mul (Class.top _) (fun z => On.image (o z (u i)) (place S i)) (Class.top _) fun z => on_others S h fun j => o z (u j)]
    simp only [inf_idem, sup_cons]

theorem sys_prodKer (u : Fin k → Member) {x : Member → L.Sub Unit} (o : ∀ m, On S.sites (x m)) : sys ⊤ (prodKer S u x) = ∏ i, sys ⊤ (x (u i)) := by
  unfold prodKer
  induction (univ : Finset (Fin k)) using Finset.cons_induction with
  | empty => rfl
  | cons i s h ih =>
    rw [prod_cons, ← ih, ← sys_perm (place S i) ⊤ (x (u i)), (perm _).map_top, sys_mul (Class.top _) (On.image (o _) _) (Class.top _) (on_others S h fun _ => o _)]
    simp only [inf_idem, sup_cons]

theorem rk_prodKer (u : Fin k → Member) {x : Member → L.Sub Unit} (o : ∀ m, On S.sites (x m)) (r : ∀ m, rk (x m) = 1 / 2) : rk (prodKer S u x) = 1 - (1 / 2) ^ k := by
  have := (congrArg Sys.rank (sys_prodKer S u o)).trans (map_prod (⟨⟨Sys.rank, Sys.rank_one⟩, Sys.rank_mul⟩ : Sys L →* ℝ) ..)
  norm_num [exc, r, -prod_div_distrib] at this; linarith

theorem exists_entropy (m : α → Member) : ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ u : Fin k → α,
    rawHull S.const (k ^ C) ⊤ (prodKer S (m ∘ u) S.member) ≤ k ^ C * (2 / k * (1 / 2) ^ k) := by
  obtain ⟨C, h⟩ := S.entropy
  obtain ⟨t, pos, lo⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun a => eventually_all.2 fun i =>
    (tendsto_id.const_mul_atTop ((m a).pos i)).eventually_ge_atTop 1)).exists
  obtain ⟨D, d, hi⟩ := ((eventually_ge_atTop (1 : ℝ)).and (eventually_all.2 fun a => eventually_all.2 fun i => eventually_ge_atTop ((m a).scale i * t))).exists
  have ge (x : ℝ) : ∀ᶠ k : ℕ in atTop, x ≤ k := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  refine ⟨C + 2, ?_⟩
  filter_upwards [ge 2, ge (Real.log D), ge (D * D), eventually_all.2 fun a => ge (size (m a).g)] with k two log sq sz u
  have := h ((univ.val.map (m ∘ u)).map (· * ⟨1, fun _ => .real t⟩)) (fun _ => D) k two (by simp) (fun _ => ⟨d, log⟩) (by
    simp only [Multiset.forall_mem_map_iff]; exact fun i _ => ⟨by simpa using sz _, fun j => by
      rw [Member.mul_scale, show Member.scale ⟨1, fun _ => .real t⟩ j = t from Leg.coe_real pos]; exact ⟨lo _ j, hi _ j⟩⟩) (k ^ (C + 2)) (by positivity)
  have e : S.prod (univ.val.map (m ∘ u)) = sys ⊤ (prodKer S (m ∘ u) S.member) := by rw [sys_prodKer S _ S.on_member, Members.prod, Multiset.map_map]; rfl
  rw [← S.act_prod, S.hull_act, e, Sys.hull_sys, excess_of_ge₂ le_top, rk_prodKer S _ S.on_member fun _ => S.rk_member, rk_top, Nat.card_unique, Nat.cast_one,
    sub_sub_cancel, div_le_iff₀ (by positivity)] at this
  grw [this, sq]; apply le_of_eq; field_simp; ring

variable (L) in
structure Pt where
  value : Member → L.Sub Unit
  on_value (m) : On S.sites (value m)
  rk_value (m) : rk (value m) = 1 / 2

variable {S}

instance (z : P → Pt L S) (m) : HasLim fun t => (z t).value m := .of_on S.countable fun _ => Pt.on_value ..

abbrev Pt.ker (u : Fin k → Member) (x : Pt L S) : L.Sub Unit := prodKer S u x.value

theorem Pt.rk_ker (u : Fin k → Member) (x : Pt L S) : rk (x.ker u) = 1 - (1 / 2) ^ k := rk_prodKer S u x.on_value x.rk_value

variable [Complete Ω] (f : SitedFieldEmbedding S.const.lin L)

@[simps] def fixedPt (g : G) : Pt L S :=
  ⟨fun m => f (S.const.toLin (S.value g m)), fun m => f.on (S.const.toLin.on (S.const_value g m) (S.on_value g m)), by simp⟩

def late : Weight (Pt L S) := (ultrafilterLimitMean (hyperfilter ℕ)).map fun n => fixedPt f (S.generic n)

instance : (late f).IsMean := inferInstanceAs (Weight.map _ _).IsMean

theorem tendsto_late (F : Pt L S → ℝ) (b : Bdd F := by fun_prop) : Tendsto F (late f).ae (𝓝 (late f F)) := by
  simpa [late, Function.comp_def] using tendsto_ultrafilterLimitMean (hyperfilter ℕ) _ (b.comp fun n => fixedPt f (S.generic n))

theorem values_lemma1 (u : Fin k → Member) (Λ) : (late f).hull Λ ⊤ (Pt.ker u) ≤ rawHull S.const Λ ⊤ (prodKer S u S.member) := le_rawHull fun C c => by
  obtain ⟨C, rfl⟩ : ∃ D, S.const.incl D = C := ⟨_, SubField.incl_toLin c⟩
  have t := S.tendsto.tendsto_excess (.const c) ((Tracks.sigma fun i => (Tracks.gen (B := fun n => S.value (S.generic n)) (u i)).copy (place S i)).map (sumMat _))
  refine (Weight.hull_le _ Λ _ _ (f C)).trans (le_of_eq ?_)
  rw [← f.map_top, f.excess_hom_eq, ← S.const.incl.excess_hom_eq, S.const.incl.map_top, prodKer_eq]
  refine congrArg (_ + Λ * ·) (ultrafilterLimitMean_eq ((t.mono_left Nat.hyperfilter_le_atTop).congr fun n => ?_))
  change _ = exc _ (prodKer S u fun m => f _)
  rw [← map_prodKer, f.excess_hom_eq, ← S.const.incl.excess_hom_eq, map_prodKer, prodKer_eq]; simp

abbrev total (m : α → Member) (k : ℕ) (z : Fin n → Pt L S) (y : Pt L S) : ℝ := ∑ u : Fin k → α, exc (common (Pt.ker (m ∘ u)) z) (y.ker (m ∘ u))

theorem exists_total (p : α → Perm Site) (m : α → Member) {ε δ : ℝ} (e : 0 < ε) (d : 0 < δ) : ∃ k n c, 0 < c ∧
    ((late f).pow n fun z => late f (total m k z)) < δ * c ∧
    ∀ (y : Pt L S) (z : Fin n → Pt L S) C, total m k z y < c → ∃ i, exc (blockOf y.value p m) C < exc (blockOf (z i).value p m) C + ε := by
  obtain _ | _ := isEmpty_or_nonempty α
  · have (x y : Pt L S) : blockOf x.value p m = blockOf y.value p m := congrArg Lin.Sub.sigma (Subsingleton.elim ..)
    exact ⟨1, 1, 1, one_pos, by unfold total; simpa, fun y z C _ => ⟨0, by simpa [this y (z 0)]⟩⟩
  obtain ⟨C, h⟩ := exists_entropy S m
  have : Nonempty (Σ _ : α, Unit) := ⟨Classical.arbitrary α, ()⟩
  obtain ⟨Φ, pack, -⟩ := S.rich.isRich_lin.out.packings (Σ _ : α, Unit)
  replace pack := pack.hom f.toHom
  have t (C : ℕ) : Tendsto (fun k : ℕ => k ^ C * Real.exp (-2 * (ε / Fintype.card α) ^ 2 * k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C (2 * (ε / Fintype.card α) ^ 2) (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, h, pos, small, lt⟩ := (h.and <| (eventually_gt_atTop 0).and <| (((t C).add (t 0)).eventually_le_const (u := 1 / 2) (by simp)).and <|
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually_lt_const (half_pos d)).exists
  refine ⟨k, k ^ C, 1 / 2 * (1 / 2) ^ k * Fintype.card α ^ k, by positivity, ?_, fun y z D l => ?_⟩
  · unfold total
    simp only [Weight.map_sum]
    have (u : Fin k → α) := ((mul_share_common_le (late f) (k ^ C) (Pt.ker (m ∘ u))).trans (values_lemma1 ..))
    simp only [Nat.cast_pow] at this
    refine (sum_le_card_nsmul _ _ _ fun u _ => le_of_mul_le_mul_left ((this u).trans (h u)) (by positivity)).trans_lt ?_
    calc _ = 2 / k * ((1 / 2) ^ k * (Fintype.card α : ℝ) ^ k) := by simp; ring
      _ < δ / 2 * ((1 / 2) ^ k * Fintype.card α ^ k) := by gcongr
      _ = _ := by ring
  by_contra! k'
  refine l.not_ge (le_trans ?_ ((le_sum_gain y z pack (fun x a => perm (p a) (x.value (m a))) (by simp [Pt.rk_value]) (C := D) (ε := ε / Fintype.card α)
    (by positivity) (by simpa using k') k).trans_eq (sum_congr rfl fun u _ => ?_)))
  · gcongr ?_ * _ * _; push_cast; linarith
  · have : HasLim fun x : Pt L S => x.ker (m ∘ u) := by unfold Pt.ker prodKer; infer_instance
    rw [common, ← gain_samp_eq_excess y z fun x => x.ker (m ∘ u), sample_values_lemma2 S _ Pt.on_value]
    exact congrArg _ (prod_congr rfl fun i _ => by simpa using sampled_perm (p (u i)) ⊤ fun x : Pt L S => x.value (m (u i)))

end RankTwoForms.Points.Stable
