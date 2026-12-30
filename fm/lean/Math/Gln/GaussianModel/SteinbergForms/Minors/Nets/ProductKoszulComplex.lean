import Gln.GaussianModel.SteinbergForms.Minors.Nets.SimplexDiagonal
import Gln.GaussianModel.SteinbergForms.Minors.Nets.RootOperators
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.DiagonalsAndKernels
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.SubspaceComplexes
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Splitting

noncomputable section
namespace SteinbergForms.Lam.Nets
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard.Stars Function Filter Topology Finset
open SteinbergRankThree.Picard (Line IsNet)
open SteinbergForms.Minors (Roots spare)
open Cell (simplex)
open scoped NNReal
export SteinbergForms.Minors (isMetric_spare spare_eq spare_ne_zero)
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]

theorem inf_sup_beside {T : DisjointFramings K V} {e : ι → Edge V} {α w} {ρ : σ → _} (h : T.Fits e α w) (r : Needs w ρ)
    (root : ∀ k i g z y, ρ i g (update z (e k).tip y) = ρ i g z) (A B : Finset ι) :
    letI D k := T.ofEdge (e k) (α k); letI X := T.source.sub (T.sectionsIn ρ) ⊓ B.inf D; X ⊓ A.sup D = A.sup (X ⊓ D ·) := by
  classical
  let c (B : Finset ι) k := if k ∈ B then α k else 0
  have le (B) : c B ≤ α := fun k => by dsimp only [c]; split; exacts [le_rfl, bot_le]
  have up (B : Finset ι) : (T.source.space ⊓ B.inf fun k => T.ofEdge (e k) (α k)) ≤ T.source.space ⊓ ⨅ k, T.ofEdge (e k) (c B k) :=
    le_inf inf_le_left <| le_iInf fun k => by
      dsimp only [c]; split; · exact inf_le_of_right_le (inf_le ‹_›)
      exact inf_le_of_left_le (T.source.sub_top.ge.trans (T.source.sub_mono fun _ _ => Edge.mem_ker.2 fun _ _ Z _ l => by simp [Set.eq_empty_of_forall_notMem l]))
  refine le_antisymm ?_ (Finset.sup_le fun v m => inf_le_inf_left _ (le_sup_of_le m le_rfl))
  rw [inf_assoc]
  refine (inf_le_inf_left _ (le_trans (inf_le_inf ?_ ?_) ((T.source.sub_inf ..).ge.trans (T.source.sub_mono
    (localSum_inf (c := fun _ : Unit => c B) (c' := fun a : A => c {a.1})))))).trans' (le_inf inf_le_left (inf_le_of_right_le
      (le_inf (le_inf (inf_le_of_right_le (Finset.sup_le fun _ _ => T.source.sub_le _)) inf_le_left) inf_le_right))) |>.trans <|
    (h.le_iSup_beside r root fun _ => sup_le (le _) (le _)).trans <| iSup_le fun (_, a) => le_sup_of_le a.2 ?_
  · exact le_trans (le_iSup_of_le () (up B)) (T.le_sub_localSum h.forest _)
  · exact Finset.sup_le fun a m => le_trans (le_iSup_of_le ⟨a, m⟩ ((le_inf (T.source.sub_le _) (by rw [inf_singleton]; rfl)).trans (up {a}))) (T.le_sub_localSum h.forest _)
  have k (k) (x : k ∈ B ∨ k = a) : ⨅ k, T.ofEdge (e k) ((c B ⊔ c {a.1}) k) ≤ T.ofEdge (e k) (α k) :=
    iInf_le_of_le k (congrArg _ ((sup_le (le _) (le _) k).antisymm (x.elim (fun x => le_sup_of_le_left (by simp [c, x]))
      fun x => le_sup_of_le_right (by simp [c, x])))).le
  exact le_inf (inf_le_inf_left _ (Finset.le_inf fun j x => k j (.inl x))) (inf_le_of_right_le (k a (.inr rfl)))

variable {R : Roots K V} {A : ℕ → R.At} {h : ℕ} {μ : Line (V → Hs₂) (V → Γ) (V → LeafGroup)} {q : Fin h → σ → (V → LeafGroup) → (V → Hs₂) → Cl} {v w : ℝ}
  {W : V → Width} {ν : σ → (V → LeafGroup) → (V → Hs₂) → ℝ≥0} {ρ : ℕ → σ → (V → LeafGroup) → (V → Hs₂) → ℝ≥0} {α : ι → Profile 𝔾} {F : ι → Edge V}

theorem acyclic_forest (forest : IsForest F) (net : IsNet μ w q) (w0 : 0 < w) (v0 : 0 < v) (sparse : ∀ k, Sparse graphSpread (simplex (G := 𝔾) (α k)).supp)
    (wide : ∀ u j, unitThicknessEdgeWidthCost * ∑ k, (F k).deg u * (α k).peak < W u j) (le : ∀ a ≤ h, W ≤ (A a).w) (nef : IsNef ν) (wt : ∀ a, IsWeight (ρ a))
    (inv : ∀ a ≤ h, (1 : Cocycle σ _ (V → Γ)).Keeps (ρ a)) (rooted : ∀ a k i g z y, ρ a i g (update z (F k).tip y) = ρ a i g z)
    (eq : ∀ a ≤ h, ∀ᶠ i in σ.𝒰, ∀ g z, spare (A a).w i g z * ρ a i g z = spare W i g z * ν i g z * μ.ω g z ^ (expo v i + a * expo w i))
    (same : ∀ a < h, (A (a + 1)).cocycle.Same ((A a).cocycle * μ.cocycle w)) (E : Finset ι) :
    letI t a c := ((A a).op (A (a + 1)) (q c)).val; letI X a := (A a).source.sub ((A a).framings.sectionsIn (ρ a))
    Acyclic t X ∧ Acyclic t fun a => X a ⊓ E.sup fun k => (A a).framings.ofEdge (F k) (simplex (α k)) := by
  have term (u k) : 0 ≤ (F k).deg u * (α k).peak := mul_nonneg (by simp) (α k).peak_nonneg
  have fits (a) : (A a).framings.Fits F (simplex <| α ·) ((A a).w - W) := ⟨forest, 1, fun k => (F k).bears_of_sparse (Cell.isCompact_supp _) (sparse k),
    fun u j => by simp only [peak_simplex, Pi.one_apply, Nat.cast_one, one_mul, Pi.sub_apply]; linarith [wide u j]⟩
  have hangs (a) (l : a ≤ h) : Needs ((A a).w - W) (ρ a) := by
    refine ⟨sub_nonneg.2 (le a l), inv a l, (μ.isNef_term nef v w a).congr ((isMetric_spare _).1.mul (wt a)) fun _ g => ?_⟩
    filter_upwards [eq a l, spare_eq (fun u j => (mul_nonneg (by simp) (sum_nonneg fun k _ => term u k)).trans (wide u j).le) (le a l)] with i x y z _
    exact mul_left_cancel₀ (spare_ne_zero W i g z) (by simpa only [y, mul_assoc, Picard.Line.term] using (x g z).symm)
  suffices k : ∀ B : Finset ι, Acyclic (fun a c => ((A a).op (A (a + 1)) (q c)).val)
      ((fun a => (A a).source.sub ((A a).framings.sectionsIn (ρ a))) ⊓ B.inf fun k a => (A a).framings.ofEdge (F k) (simplex (α k))) from
    ⟨by simpa using k ∅, (Acyclic.finsetSup k (fun a l => inf_sup_beside (fits a) (hangs a l) (rooted a)) E).congr (by simp) fun _ _ _ _ _ => rfl⟩
  intro B
  let τ (n : ℕ) : σ → _ := ∏ k ∈ B, stepWeight (F k) (α k) (1 / (n + 1))
  have needs (n) : Needs (fun u _ => unitThicknessEdgeWidthCost * ∑ k, (F k).deg u * (α k).peak) (τ n) :=
    needs_mono (needs_prod fun k => needs_stepWeight (F k) (sparse k) Nat.one_div_pos_of_nat) fun u j => by
      simp only [Finset.sum_apply, ← mul_sum]
      exact mul_le_mul (Nat.cast_le.2 (by unfold unitThicknessEdgeWidthCost; omega)) (sum_le_univ_sum_of_nonneg (term u)) (sum_nonneg fun k _ => term u k) (by simp)
  refine .of_tendsto (X := fun n a => (A a).source.sub ((A a).framings.sectionsIn (ρ a * τ n))) (fun n => ?_) fun a l => ?_
  swap
  · rw [Pi.inf_apply, Finset.inf_apply]
    exact (tendsto_stepWeight (fits a) (hangs a l) (rooted a) sparse B).comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => Set.mem_Ioi.2 (Nat.one_div_pos_of_nat (n := n))⟩)
  clear_value τ
  let j (a : ℕ) := (A 0).cocycle * μ.cocycle w ^ a
  let β := μ.term (fun i g z => spare W i g z * ν i g z * τ n i g z) v w
  have wd : IsWide (Polarisation.pi fun _ : V => polarisation).ω fun i g z => spare W i g z * ν i g z * τ n i g z := by
    simpa only [mul_right_comm _ (τ n _ _ _)] using (isWide_of_needs (needs n) wide).mul_right nef
  have e (a) (l : a ≤ h) : ∀ᶠ i in σ.𝒰, ∀ g z, spare (A a).w i g z * (ρ a i g z * τ n i g z) = β a i g z :=
    (eq a l).mono fun i e g z => by rw [← mul_assoc, e, mul_right_comm]; rfl
  have T (a) (l : a ≤ h) : (A a).framings.sectionsIn (ρ a * τ n) = R.pi.T (j a) (β a) := R.pi.T_eq_of_same (by
    induction a with
    | zero => simp only [j, pow_zero, mul_one]; rfl
    | succ a ih => simpa only [j, pow_succ, ← mul_assoc] using! (same a l).trans ((ih (by omega)).mul (.refl _))) (e a l)
  have step (a) : (j (a + 1)).Same (j a * μ.cocycle w) := by simp only [j, pow_succ, mul_assoc]; rfl
  have succ (a) : β (a + 1) = β a * μ.weight w := by ext : 3; simp only [β, Picard.Line.term, Pi.mul_apply, Picard.Line.weight]; ring
  have keeps (a) : (j a).Keeps (β a) := by
    induction a with
    | zero => exact (((Cocycle.Keeps.pi fun _ => keeps_metric _).mul ((inv 0 h.zero_le).mul_right (needs n).keeps)).congr
        ((e 0 h.zero_le).mono fun _ => funext₂))
    | succ a ih => exact succ a ▸ (ih.mul (μ.keeps_weight w)).same (step a).symm
  refine acyclic_sub (L := R.pi) (fun a => (A a).source) (q := fun c => R.pi.times (q c))
    (fun c d => (net.power c).toIsTimes.commute_times (net.power d).toIsTimes) (fun _ => inf_le_left) (fun a l c s m => ?_) fun f m z => ?_
  · rw [T _ l.le] at m; rw [T _ l, succ]
    exact (net.power c).toIsSect.times_mem_T_of_le (fun γ => .of_forall fun i => by ext; simp [j, pow_succ, mul_assoc]) (μ.isWide_term wd v w a).1
      (fun R g => ((net.power c).le R g).mono fun i l z m => (mul_comm ..).trans_le (mul_le_mul_right (by simpa using! l z m) _)) m
  · simp only [T _ (card_le _)] at m ⊢
    exact net.koszul_of_eq w0 v0 _ wd step z (fun _ => .of_forall fun _ _ _ => rfl) keeps m

end SteinbergForms.Lam.Nets
