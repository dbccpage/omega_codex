import Gln.GaussianModel.RankTwo.Points.Skew.Defs
import Gln.GaussianModel.RankTwo.Points.Values.GenericMeanCriterion
import Gln.GaussianModel.RankTwo.Descent.Modules.ValuedFields

noncomputable section
namespace RankTwoForms.Heights.Complete.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Points Stable Descent Filter Topology Equiv

variable {Ω K k : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] [Tensor k] [Complete k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K}
  {Q : Sample S f} {γ : Weight Q.P} {I P α ι κ : Type} [Finite α] [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {σ δ : I → ℝ} {n : ℕ}

theorem pow_ultralimit (w : Weight P) [w.IsMean] (F : I → (Fin n → P) → ℝ) (b : Bdd fun a : _ × _ => F a.1 a.2 := by fun_prop) :
    ((Weight.ulim 𝒰 fun _ => w).pow n fun z => ultrafilterLimitMean 𝒰 fun j => F j (z · j)) = ultrafilterLimitMean 𝒰 fun j => w.pow n (F j) := by
  induction n with
  | zero => exact (ultrafilterLimitMean _).congr fun j => congrArg (F j) (Subsingleton.elim ..)
  | succ n ih =>
    have ⟨C, c⟩ := b
    simp only [Weight.pow_succ_apply]
    refine (Weight.congr _ fun x => ?_).trans (Weight.ulim_ultrafilterLimitMean_comm _ (.of_forall fun j _ => Weight.abs_le_const _ fun _ => c (j, _)))
    rw [← ih (fun j z => F j (Fin.cons (x j) z)) ⟨C, fun _ => c (_, _)⟩]
    congr! 5 with z j; exact Fin.comp_cons (· j) x z

def Sees (x : Galois.Point (FieldUltrapower 𝒰 K) k) : Prop := ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (m : Mat ι κ) (X : I → K.Sub ι) [HasLim X],
  (ultrafilterLimitMean 𝒰 fun i => rk ((red (X i)).map m)) ≤ rk ((x (ulim 𝒰 X)).map m)

theorem sees_redPoint (V : ValuedProd 𝒰 (fun _ => K) δ) (p : ∀ᶠ i in 𝒰, 0 < δ i) : Sees V.redPoint := fun _ _ _ _ m X _ =>
  ge_of_tendsto (tendsto_test_zero ..) <| eventually_mem_nhdsWithin.mono fun _ t =>
    le_of_tendsto_of_tendsto (tendsto_ultrafilterLimitMean 𝒰 _) (V.tendsto_test m X t) (p.mono fun _ p => rk_map_red_le_test _ _ (mul_pos t p))

theorem sees_point (V : ValuedProd 𝒰 (fun _ => K) δ) (p : ∀ᶠ i in 𝒰, 0 < δ i) : Sees V.point := fun _ _ _ _ m X _ =>
  (sees_redPoint V p m X).trans ((rk_map_red_le_test _ _ one_pos).trans (test_le_rk_map _ _ one_pos))

instance (C : S.const.lin.Sub ι) : HasLim fun i => nearEmb S f (σ i) C := let ⟨_, c, o⟩ := exists_on C; .of_on c fun _ => SitedFieldEmbedding.on _ o

instance (z : I → Q.P) (m : I → Member) : HasLim fun i => Q.value (z i) (m i) := .of_on S.countable fun _ => Q.on_value ..

variable (S) in
def fixedBlock (p : α → Perm Site) (g : α → Member) (n : ℕ) : S.const.lin.Sub (Σ _ : α, Unit) :=
  blockOf (fun m => S.const.toLin (S.value (S.generic n) m)) p g

theorem excess_blockOf_eq_ultrafilterLimitMean (f : SitedFieldEmbedding S.const.lin k) (p : α → Perm Site) (g C) :
    exc (Fun.const k C) (blockOf (fun m => fnOver S f (S.member m)) p g) = ultrafilterLimitMean (hyperfilter ℕ) fun n => exc C (f (fixedBlock S p g n)) := by
  refine .trans ?_ (share_ultrafilterLimitMean (fun n => f (fixedBlock S p g n)) C).symm
  simp [fnOver_member, fixedBlock, blockOf]

namespace Sees
variable {x : Galois.Point (FieldUltrapower 𝒰 K) k} (s : Sees x) (h : Q.IsGeneric γ) (r : Q.KeepsRanks γ) (t : Tendsto σ 𝒰 atTop)
include s r t

omit [Complete k] in
theorem exists_emb : ∃ f' : SitedFieldEmbedding S.const.lin k, ∀ ⦃ι : Type⦄ [Finite ι] (X : S.const.lin.Sub ι), f' X = x (ulim 𝒰 fun i => nearEmb S f (σ i) X) := by
  refine ⟨(x.comp (SitedFieldEmbedding.ulim 𝒰 fun i => nearEmb S f (σ i)).toPoint).toSitedFieldEmbedding fun ι _ X Y => ?_, fun _ _ _ => rfl⟩
  rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod]
  refine (ultrafilterLimitMean_eq ?_).ge.trans (s _ fun i => nearEmb S f (σ i) (X.prod Y))
  generalize X.prod Y = C, (.fst + .snd : Mat (ι ⊕ ι) ι) = m
  have := ((r (α := Empty) (n := 0) nofun nofun C (m.comp .snd)).comp t).const_sub (rk (C.map m))
  have e (i) : rk ((nearEmb S f (σ i) C).map m) = rk (C.map m) := by rw [← Hom.map_map, Emb.rk_eq]
  simpa [Spec.testLoss, ← Lin.Sub.map_map, -SitedFieldEmbedding.comp_apply, e] using this

include h

theorem tendsto_excess₂ [γ.IsMean] (p : α → Perm Site) (g) (C : I → K.Sub _) :
    Tendsto (fun z : I → Q.P => exc (x (ulim 𝒰 C)) (x (ulim 𝒰 fun i => blockOf ((Q.near (σ i)).value (z i)) p g))) (Weight.ulim 𝒰 fun _ => γ).ae
      (𝓝 (ultrafilterLimitMean (hyperfilter ℕ) fun n => exc (x (ulim 𝒰 C)) (x (ulim 𝒰 fun i => nearEmb S f (σ i) (fixedBlock S p g n))))) := by
  obtain ⟨f', e⟩ := s.exists_emb r t
  have gen (i) := h.twist (.act S (.of 1 (σ i)))
  let R : Sample S f' := ⟨I → Q.P, fun z m => x (ulim 𝒰 fun i => Q.value (z i) (m * .of 1 (σ i))),
    fun _ _ => x.on (on_ultralimit (.of_forall fun _ => Q.on_value ..)), fun _ _ => (x.rk_eq _).trans (tendsto_nhds_unique (tendsto_rk_ultralimit ..) (by simp [Q.rk_value]))⟩
  have lim (T : Test) (z : Fin T.n → I → Q.P) (a : (Lattices.G ⊕ Fin T.n) × Member) :
      HasLim fun i => Sum.elim (fun g m => nearEmb S f (σ i) (S.const.toLin (S.value g m))) (fun j => (Q.near (σ i)).value (z j i)) a.1 a.2 := by
    rcases a with ⟨_ | _, _⟩ <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have block (T : Test) (z) : R.block T z = x (ulim 𝒰 fun i => (Q.near (σ i)).block T (z · i)) := by
    simp only [Sample.block, Test.block, blockOf, ultralimit_sigma, ultralimit_perm, Lax.map_sigma, Galois.Point.map_perm]
    congr! 3 with a
    rcases T.x a with ⟨_ | _, _⟩; exacts [e _, rfl]
  have type := R.generic_iff.1 <| R.generic_map_of_tests (w := .ulim 𝒰 fun _ => γ) (fun m ε p => ?_) (fun T _ o => ?_) fun T _ o => ?_
  · have := type.tendsto_excess (Tracks.const (X := Fun.const k (x (ulim 𝒰 C))) ⟨_, trivial, rfl⟩) (.sigma fun a => .copy (.gen (g a)) (p a))
    simp only [← e, ← excess_blockOf_eq_ultrafilterLimitMean]
    simpa [blockOf, R, Lax.map_sigma] using this
  · refine (Metric.tendsto_nhds.1 (S.continuous_member.tendsto m) ε p).mono fun u d => ?_
    have a (i) := γ.ae_iff.1 (((gen i).type_const.tendsto_dist (.gen u) (.gen m)).eventually_le_const d)
    refine ((Weight.ae_ulim_iff_tendsto_prob_zero (fun _ => γ) (p := fun i z => dist ((Q.near (σ i)).value z u) ((Q.near (σ i)).value z m) ≤ ε)).2
      (by simp only [a, tendsto_const_nhds])).mono fun z l => (x.toSpec.dist_le ..).trans (le_of_tendsto (tendsto_dist_ultralimit ..) l)
  · refine ((Weight.mono _ fun z => ?_).trans_eq (pow_ultralimit γ fun i z => rk (((Q.near (σ i)).block T z).map T.mat))).trans
      (Weight.le_const _ fun i => ((gen i).passes T).mean_le o)
    rw [block, ultrafilterLimitMean_eq (tendsto_rk_ultralimit ..), ultralimit_map₂, ← x.rk_eq]
    exact rk_mono (Lax.map_le ..)
  · refine le_trans ?_ ((pow_ultralimit γ fun i z => rk ((red ((Q.near (σ i)).block T z)).map T.mat)).ge.trans (Weight.mono _ fun z => block T z ▸ s _ _))
    refine (ultrafilterLimitMean_eq ?_).ge
    have mean (i) := (gen i).generic.pow_eq (isJoint_testRank (nearEmb S f (σ i)) T)
    simp only [limitMean_pow_testRank, pow_map] at mean
    choose u hu using fun a => Sum.isRight_iff.1 (o a)
    have := ((r T.p (fun a => (u a, (T.x a).2)) (⊤ : S.const.lin.Sub Unit) (T.mat.comp .fst)).comp t).const_sub (T.generic S)
    rw [sub_zero] at this
    refine this.congr fun i => ?_
    rw [← mean i, Function.comp, ← Weight.map_sub]
    exact Weight.congr _ fun z => by simp [Spec.testLoss, testRank, Sample.block, Test.block, blockOf, hu, ← Lin.Sub.map_map, Sample.joint]

end Sees

theorem tendsto_block [Unbounded (𝒰 : Filter I)] (h : Q.IsGeneric γ) (r : Q.KeepsRanks γ) (t : Tendsto σ 𝒰 atTop) (V : ValuedProd 𝒰 (fun _ => K) δ)
    (d : ∀ᶠ i in 𝒰, 0 < δ i) (p : α → Perm Site) (g) (C : I → K.Sub _) [HasLim C] :
    Tendsto (fun j : ℝ × I => γ fun z => |excMod j.1 (C j.2) (blockOf ((Q.near (σ j.2)).value z) p g) -
      ultrafilterLimitMean (hyperfilter ℕ) fun n => exc (red (V.lim C)) (red (V.lim fun i => nearEmb S f (σ i) (fixedBlock S p g n)))|) (depths 𝒰 (𝓝[>] 0) δ) (𝓝 0) := by
  have := h.isMean
  generalize hc : (ultrafilterLimitMean (hyperfilter ℕ) fun n => exc (red (V.lim C)) _) = c
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒱 le => ?_
  have snd := tendsto_snd_depths.mono_left le
  have : Unbounded (𝒱 : Filter (ℝ × I)) := .of_tendsto snd
  have pos : ∀ᶠ j : ℝ × I in 𝒱, 0 < j.1 := le (depths_pos eventually_mem_nhdsWithin d)
  obtain ⟨W, -⟩ := exists_valuedProd 𝒱 (fun _ => K) pos
  have := HasLim.comp C (Prod.snd (α := ℝ))
  have same (B : I → K.Sub _) [HasLim B] {s} (p : 0 < s) : excMod s (W.lim (C ·.2)) (W.lim (B ·.2)) = exc (red (V.lim C)) (red (V.lim B)) := by
    have := HasLim.comp B (Prod.snd (α := ℝ))
    refine tendsto_nhds_unique (W.tendsto_excMod_lim pos _ _ p) (.mono_left (tendsto_depths (v := fun t => excMod (s * t) (V.lim C) (V.lim B)) ?_ ?_) le)
    · exact eventually_mem_nhdsWithin.mono fun t q => by simpa only [mul_assoc] using V.tendsto_excMod_lim d C B (mul_pos p q)
    · exact (tendsto_excMod_zero ..).comp (by simpa using (TendstoNhdsWithinIoi.const_mul p tendsto_id (c := 0)))
  have hi := (sees_point W pos).tendsto_excess₂ h r (t.comp snd) p g (C ·.2)
  have lo := (sees_redPoint W pos).tendsto_excess₂ h r (t.comp snd) p g (C ·.2)
  simp only [ValuedLimit.redPoint_apply, ValuedLimit.point_ultralimit₂, Function.comp] at hi lo
  rw [(Weight.congr _ fun n => tendsto_nhds_unique (tendsto_excMod_atTop ..)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ q => (same (fun i => nearEmb S f (σ i) (fixedBlock S p g n)) q).symm))).trans hc] at hi
  rw [(Weight.congr _ fun n => tendsto_nhds_unique (tendsto_excMod_zero ..)
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ q => (same (fun i => nearEmb S f (σ i) (fixedBlock S p g n)) q).symm))).trans hc] at lo
  have mid := tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun _ => red_le_excMod _ _ one_pos) fun _ => reducedExcess_le_excess _ _ one_pos
  let F (j : ℝ × I) (z : Q.P) := |excMod j.1 (C j.2) (blockOf ((Q.near (σ j.2)).value z) p g) - c|
  have bdd : ∀ᶠ j in 𝒱, ∀ z, |F j z| ≤ Nat.card (Σ _ : α, Unit) + |c| := pos.mono fun j p z => by
    grw [abs_abs, abs_sub, abs_of_nonneg (excMod_nonneg _ _ p.le), excMod_le_rk _ _ p, rk_le_card]
  convert tendsto_ultrafilterLimitMean_of_le (bdd.mono fun j b => γ.abs_le_const b)
  rw [← Weight.ulim_ultrafilterLimitMean_comm (fun _ => γ) bdd, ← (tendsto_ae_iff (by simp only [excMod_eq_excess _ _ one_pos]; fun_prop)).1 mid]
  exact Weight.congr _ fun z => (ultrafilterLimitMean_eq (by
    simpa only [one_mul] using ((W.tendsto_excMod_lim pos (C ·.2) (fun j => blockOf ((Q.near (σ j.2)).value (z j)) p g) one_pos).sub_const c).abs)).symm

end RankTwoForms.Heights.Complete.Pads
