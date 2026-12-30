import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Rescale

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Topology ValuedField
open Filter (Tendsto)
open Maass.Adic (Scalars)
open Maass.Reduction.ValuationRanks.Valuations (Numbers ord)

variable {K L : Lin} {I ι κ : Type} [Finite ι] [Finite κ] {d : κ → ℝ} {θ : ℝ} {f : Mat ι κ}

def rowGraph (G : κ → L.Sub (Unit ⊕ Unit)) (f : Mat ι κ) (X : L.Sub ι) : L.Sub (ι ⊕ κ) :=
  X.comap .fst ⊓ inter fun k => (G k).comap (.prod ((Mat.pull fun _ => k).comp f) (.pull fun _ => k))

@[simp] theorem rel_rowGraph {G} {X : L.Sub ι} {x y} : (rowGraph G f X).Rel x y ↔ x ∈ X ∧ ∀ k, (G k).Rel (fun _ => f.app x k) fun _ => y k := by
  simp [rowGraph, Lin.Sub.Rel]

@[simp] theorem map_rowGraph (φ : Hom L K) (G X) : φ (rowGraph G f X) = rowGraph (fun k => φ (G k)) f (φ X) := by simp [rowGraph]

theorem rk_rowGraph [Ranked L] (g : κ → L.Map Unit Unit) (X) : rk (rowGraph (fun k => (g k).graph) f X) = rk X := by
  rw [← rk_map_fst_add, ← add_zero (rk X), ← rk_bot (α := L.Sub κ)]; congr 2 <;> ext x
  · simpa only [mem_map_fst, rel_rowGraph, Lin.Map.rel_graph] using ⟨fun ⟨_, m, _⟩ => m, fun m => ⟨fun k => g k (fun _ => f.app x k) (), m, fun _ => rfl⟩⟩
  · rw [mem_comap_inr, rel_rowGraph]; simp [funext_iff, eq_comm]

theorem ValuedField.ball_le_rows [Tensor K] [ValuedField K] (h : ∀ k, 0 ≤ d k) :
    ball θ ≤ (inter fun k => (ball (θ - d k) : K.Mod Unit).comap (.pull fun _ => k)).comap f := fun x m => mem_inter.2 fun k => by
  simpa using ball_le_ball (sub_le_self θ (h k)) (mem_ball_iff.1 (ball_le_comap f θ m) k)

theorem ValuedField.test_rowGraph [Tensor K] [ValuedField K] (X : K.Sub ι) (h : ∀ k, 0 ≤ d k) (p : 0 < θ) :
    let Z : K.Mod ι := (inter fun k => (ball (θ - d k) : K.Mod Unit).comap (.pull fun _ => k)).comap f
    lat X ≲ Z ∧ θ * test θ .snd (rowGraph (fun k => scalarGraph (d k)) f X) = len (lat X) Z := by
  intro Z
  set R := rowGraph (fun k => scalarGraph (d k)) f X
  have w : lat X ≲ Z := ⟨θ, (twist_lat θ X).trans_le (inf_le_right.trans (ball_le_rows h))⟩
  have rel (x y) : (sub R).Rel x y ↔ x ∈ sub X ∧ y = fun k => scalar (d k) (f.app x k) := by
    rw [map_rowGraph, rel_rowGraph]; simp [Lin.Sub.Rel, mem_scalarGraph, funext_iff]
  have mem (t) (y : κ → (Data.lin K).M) : (fun k => scalar (d k) (y k)) ∈ (ball t : K.Mod κ) ↔ ∀ k, (fun _ => y k) ∈ (ball (t - d k) : K.Mod Unit) :=
    mem_ball_iff.trans (forall_congr' fun k => by simpa using mem_twist (t := d k) (Y := (ball (t - d k) : K.Mod Unit)) (x := fun _ => y k))
  replace rel (x y) : (lat R).Rel x y ↔ x ∈ lat X ∧ y = fun k => scalar (d k) (f.app x k) := by
    rw [lat, ← ball_prod, rel_inf, rel, rel_prod]
    exact ⟨fun m => ⟨⟨m.1.1, m.2.1⟩, m.1.2⟩, fun ⟨m, e⟩ => ⟨⟨m.1, e⟩, m.2, e ▸ (mem ..).2 fun k =>
      ball_le_ball (sub_le_self 0 (h k)) (mem_ball_iff.1 (ball_le_comap f 0 m.2) k)⟩⟩
  have e : (lat R).map .fst = lat X := by ext; rw [mem_map_fst]; simp only [rel, exists_eq_right]
  refine ⟨w, ?_⟩
  rw [test, mul_div_cancel₀ _ p.ne', ← e, len_map .fst _ Z (e ▸ w), len_map .snd (lat R) (ball θ)]
  refine len_congr_right (rel_ext fun x y => ?_)
  simp only [rel_inf, rel, rel_comap_fst, rel_comap_snd]
  exact and_congr_right fun m => by rw [m.2, mem]; simp [Z]

theorem ValuedLimit.tendsto_rows [ValuedLimits] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {L : I → Lin} [∀ i, World (L i)] [∀ i, Sheaves (L i)]
    [∀ i, Places (L i)] [∀ i, HasCopies (L i)] {V : ∀ i, (L i).Div} {v : ∀ i, (L i).Place} (A : ValuedLimit 𝒰 L fun i => testAt (V i) (v i))
    (n : ∀ i, Numbers (V i)) (o : ∀ᶠ i in 𝒰, 0 < ord (V i) (v i)) (f : Mat ι κ) (X : ∀ i, (L i).Sub ι) [HasLim X] (h : ∀ k, 0 ≤ d k) (p : 0 < θ) :
    Tendsto (fun i => θ * testAt (V i) (v i) θ .snd (rowGraph (fun k => (Scalars.val ((n i).toFun (d k))).graph) f (X i))) 𝒰
      (𝓝 (len (lat (A.lim X)) ((inter fun k => (ball (θ - d k) : A.K.Mod Unit).comap (.pull fun _ => k)).comap f))) := by
  obtain ⟨B, g⟩ := ValuedLimits.of_places 𝒰 L n v (θ := fun _ => 1) (o.mono fun _ o => ⟨o, one_pos⟩)
  obtain ⟨σ, -, e, t⟩ := B.exists_iso A one_pos (by simp)
  have s : IsScalingEmbedding σ 1 := ⟨one_pos, by intros; apply t; assumption⟩
  let G (i k) := (Scalars.val ((n i).toFun (d k))).graph
  have _ (k) : HasLim (G · k) := .of_on Set.countable_empty fun _ => Scalars.on_val _
  have : HasLim fun i => rowGraph (G i) f (X i) := by unfold rowGraph; infer_instance
  have lim : (B.lim fun i => rowGraph (G i) f (X i)) = rowGraph (fun k => scalarGraph (d k)) f (B.lim X) := by
    refine eq_of_le_of_rk_le (le_inf (B.lim_le_comap (.of_forall fun _ => inf_le_left)) fun x m => mem_inter.2 fun k => ?_) ?_
    · simp only [g, mul_one]; exact B.lim_le_comap (Z := (G · k)) (.of_forall fun _ _ m => mem_inter.1 (mem_inf.1 m).2 k) m
    rw [B.rk_lim_eq ((B.tendsto_rk X).congr fun i => (rk_rowGraph ..).symm)]
    simpa [Prevaluation.scalarRel_unit] using (rk_rowGraph (f := f) (fun k => scalarMap (d k)) (B.lim X)).le
  obtain ⟨w, k⟩ := test_rowGraph (f := f) (B.lim X) h p
  convert (B.tendsto_test_lim .snd (fun i => rowGraph (G i) f (X i)) p).const_mul θ using 2
  · simp only [mul_one, G]
  rw [lim, k]; simpa [e] using s.len_mod _ _ w

theorem testAt_rowGraph_le [ValuedLimits] [World L] [Sheaves L] [Places L] [HasCopies L] {V : L.Div} {v : L.Place} (n : Numbers V) (o : 0 < ord V v)
    (f : Mat ι κ) (X Y : L.Sub ι) (h : ∀ k, 0 ≤ d k) (p : 0 < θ) : testAt V v θ .snd (rowGraph (fun k => (Scalars.val (n.toFun (d k))).graph) f X) ≤
      testAt V v θ .snd (rowGraph (fun k => (Scalars.val (n.toFun (d k))).graph) f Y) + (testAt V v).exc θ X Y := by
  obtain ⟨B, -⟩ := ValuedLimits.of_places (Filter.hyperfilter ℕ) _ (fun _ => n) (fun _ => v) (θ := fun _ => 1) (.of_forall fun _ => ⟨o, one_pos⟩)
  have A : ValuedLimit (Filter.hyperfilter ℕ) (fun _ => L) fun _ => testAt V v := by simpa only [mul_one] using B
  have t (X : L.Sub ι) := tendsto_const_nhds_iff.1 (A.tendsto_rows (fun _ => n) (.of_forall fun _ => o) f (fun _ => X) h p)
  rw [← mul_le_mul_iff_right₀ p, mul_add, t, t, tendsto_const_nhds_iff.1 (A.tendsto_excMod (fun _ => X) (fun _ => Y) p), mul_excMod _ _ p]
  generalize (A.lim fun _ => X) = X, (A.lim fun _ => Y) = Y
  generalize e : (inter fun k => (ball (θ - d k) : A.K.Mod Unit).comap (.pull fun _ => k)).comap f = Z
  have l : ball θ ≤ Z := e ▸ ball_le_rows h
  rw [← len_inf_of_le (Z := _ ⊔ _) (lat_le_ball X), sup_comm, sup_inf_assoc_of_le _ (ball_le_ball p.le), sup_comm, ← len_sup_of_le (Y := lat Y) l, add_comm]
  exact len_triangle _ (lat Y ⊔ ball θ) _ ⟨θ, (twist_lat θ X).trans_le (inf_le_right.trans le_sup_right)⟩
    ⟨θ, (Lax.mono _ (sup_le (lat_le_ball Y) (ball_le_ball p.le))).trans (by simpa)⟩

end RankTwoForms
