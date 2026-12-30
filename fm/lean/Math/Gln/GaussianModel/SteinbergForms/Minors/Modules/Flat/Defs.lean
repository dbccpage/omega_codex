import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.NarrowLeaf
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.SplittingOperator
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.SplitQuotient
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.HomologyRank
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryMapLaws

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
export SteinbergRankThree.Picard.Modules (Exact defect chains koszulMap exact_iff)
open SteinbergRankThree.Picard.Modules.Flat (kos kosMatrix sum_kosMatrix)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] (S : Variety Ω G P) (ι : Type) [Fintype ι] (h l J : ℕ)

structure Net where
  T : ℕ → Tuple Ω G P ι
  op : ℕ → Fin l → Ω.Map Unit Unit
  sites : Set Site
  countable : sites.Countable
  mem (a i) : (T a).frame i ∈ S.frames
  subset (a) : (T a).sites ⊆ sites
  on_op (a j) : On sites (op a j).graph
  comm (a i j) : op (a + 1) i * op a j = op (a + 1) j * op a i

structure Test extends Net S ι h where
  (top bot : ℕ → Ω.Sub Unit)
  on_top (a) : On sites (top a)
  on_bot (a) : On sites (bot a)
  maps {a} (i) : a < h → (op a i).image (top a) ≤ top (a + 1) ∧ (op a i).image (bot a) ≤ bot (a + 1)

structure Tree where
  M : Tuple Ω G P ι
  twig : Fin J → Net S ι l
  mem (i) : M.frame i ∈ S.frames
  apart (c) : Disjoint M.sites (twig c).sites
  disjoint : Pairwise fun b c => Disjoint (twig b).sites (twig c).sites
  unit (c a) : ((twig c).T a).unit = ((twig c).T 0).unit
  space (c a j X) : ((twig c).op a j).image X ≤ ((twig c).T (a + 1)).space
  diag (c a j α) : ((twig c).op a j).image (hang M ((twig c).T a) α) ≤ hang M ((twig c).T (a + 1)) α

variable {S ι h l J}

namespace Tree
variable (X : Tree S ι l J) (k : Fin J → ℕ) (α : Cell G)

def toStarFamily : StarFamily ι (Fin J) S := .of X.M (fun c => (X.twig c).T (k c)) X.mem (fun _ => Net.mem _ _) (fun c => (X.apart c).mono_right (Net.subset ..))
  fun _ _ n => (X.disjoint n).mono (Net.subset ..) (Net.subset ..)

abbrev top : Ω.Sub Unit := (X.toStarFamily k).top univ
abbrev treeDiagonals : Ω.Sub Unit := (X.toStarFamily k).starDiagonals univ fun _ _ => α

structure Shape (R : Set Site) (w : ι → Width) (ε : ℝ) (d : ι → Width) (n : ℕ) : Prop where
  root : Fresh S R X.M w
  off (c) : Disjoint R (X.twig c).sites
  width (c) : ∀ a ≤ n, ∀ i, (((X.twig c).T a).frame i).width = fun j => ε + a * d i j

structure Resolves (t : Test S ι h) (β : ι → Cell G) (n : ℕ) : Prop where
  diag {a} (i) : a < h → (t.op a i).image (hang X.M (t.T a) β) ≤ hang X.M (t.T (a + 1)) β
  own {k : Fin J → ℕ} : (∀ c, k c ≤ n) → Exact t.op (t.top · ⊓ X.top k) (fun a => t.bot a ⊔ hang X.M (t.T a) β ⊔ X.treeDiagonals k α) 0
  leaf {k : Fin J → ℕ} {a} (c) : a ≤ h → (∀ c, k c ≤ n) → Exact (fun d => (X.twig c).op (k c + d)) (fun d => t.top a ⊓ X.top (k + Pi.single c d))
    (fun d => t.bot a ⊔ hang X.M (t.T a) β ⊔ X.treeDiagonals (k + Pi.single c d) α) 0

end Tree

structure Test.Regular (t : Test S ι h) (β : ι → Cell G) (d : ι → Width) : Prop where
  fits (a i) : S.Fits ((t.T a).frame i) (β i)
  peak (i) : S.bound • (β i).peak ≤ 1
  tree : ∃ l, ∀ J n, ∀ w ≥ 1, ∀ ε > 0, ∀ R ⊇ t.sites, R.Countable →
    ∃ X : Tree S ι l J, X.Shape R w ε d n ∧ ∃ᶠ α in G.thin, X.Resolves α t β n

variable {t : ℕ → Fin h → Ω.Map Unit Unit} {N Z : ℕ → Ω.Sub Unit} {R : Set Site} {Q : Ω.Sub Unit}

set_option linter.unusedSectionVars false

theorem image_chains (m : ∀ a < h, ∀ i, (t a i).image (N a) ≤ N (a + 1)) : (koszulMap t).image (chains h N) ≤ chains h N :=
  Lin.Map.image_le_iff.2 fun x k => Lin.Map.mem_preimage.2 <| Lin.Sub.mem_pi.2 fun I => by
    rw [SteinbergRankThree.Picard.Modules.koszulMap_apply]
    exact sum_mem fun c i => zsmul_mem (card_erase_add_one i ▸ m _ ((card_erase_lt_of_mem i).trans_le (card_finset_fin_le I)) c
      (Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pi.1 k _, rfl⟩)) _

theorem koszul_koszul (comm : ∀ a i j, t (a + 1) i * t a j = t (a + 1) j * t a i) (x) : koszulMap t (koszulMap t x) = 0 := by
  have zero (I K) : ∑ J, kosMatrix t I J * kosMatrix t J K = 0 := by
    have n : SteinbergRankThree.Picard.Modules.Flat.IsNet t ⊤ ⊤ := ⟨by simp, by simp, fun c d _ => by rw [← mul_assoc, comm, mul_assoc]⟩
    simpa [← sum_kosMatrix, Pi.single_apply] using congrFun (n.kos_kos (f := Pi.single K 1) fun _ => trivial) I
  have app (x I) : (fun i => koszulMap t x (I, i)) = ∑ J, kosMatrix t I J fun i => x (J, i) := by ext; simp [koszulMap, kosMatrix]
  ext ⟨I, i⟩
  refine (congrFun (app _ I) i).trans (congrFun (g := (0 : Unit → Ω.M)) ?_ i)
  simp only [app, map_sum]; rw [sum_comm]
  exact sum_eq_zero fun K _ => by simpa using congr($(zero I K) fun i => x (K, i))

theorem defect_inf (comm : ∀ a i j, t (a + 1) i * t a j = t (a + 1) j * t a i) (o : ∀ a i, On R (t a i).graph) (on : ∀ a, On R (N a)) (q : On Rᶜ Q)
    (n : ∀ a < h, ∀ i, (t a i).image (N a) ≤ N (a + 1)) (z : ∀ a < h, ∀ i, (t a i).image (Z a) ≤ Z (a + 1)) : On R (koszulMap t).graph ∧
    defect t (N · ⊓ Q) Z = exc (chains h N ⊓ Q.pow _) (chains h Z) - 2 * exc ((koszulMap t).image (chains h N) ⊓ Q.pow _) (chains h Z) := by
  have k : On R (koszulMap t).graph := Class.HasMap.matrix fun I J =>
    ((On R).subring Unit).sum_mem fun c _ => ite_mem.2 ⟨fun _ => zsmul_mem (o ..) _, fun _ => zero_mem _⟩
  have c : chains h (N · ⊓ Q) = chains h N ⊓ Q.pow _ := by
    rw [chains, pi_inf]; congr 1; ext; simp only [Lin.Sub.mem_pow, Lin.Sub.mem_pi, Prod.forall, Unique.forall_iff]
  have e : (koszulMap t).image (chains h N ⊓ Q.pow _) = (koszulMap t).image (chains h N) ⊓ Q.pow _ := by
    have a : On R (chains h N) := Class.pi _ fun _ => on _
    refine eq_of_le_of_rk_le (le_inf (Lin.Map.image_mono _ inf_le_left) ((Lin.Map.image_mono _ inf_le_right).trans (image_pow_le (On.indep_compl k q)))) ?_
    have x := (koszulMap t).rk_exact (chains h N); have y := (koszulMap t).rk_exact (chains h N ⊓ Q.pow _)
    rw [inf_right_comm, rk_inf_pow (by unfold Lin.Map.ker; sites), rk_inf_pow (by sites)] at y
    rw [rk_inf_pow (by sites)]; linear_combination rk Q * x - y
  have a := image_chains (N := (N · ⊓ Q)) fun a l i => image_inf_le (n a l i) (image_le_of_off (o a i) q disjoint_compl_right)
  rw [← e, ← c, defect]
  generalize chains h (N · ⊓ Q) = A at a
  have b : (koszulMap t).image A ⊔ chains h Z ≤ (koszulMap t).preimage (chains h Z) :=
    sup_le (Lin.Map.image_le_iff.2 fun x _ => by simp [koszul_koszul comm]) (Lin.Map.image_le_iff.1 (image_chains z))
  have p := excess_add_excess₂ A ((koszulMap t).image A) (chains h Z)
  have x := (koszulMap t).rk_exact A; have y := (koszulMap t).rk_exact (A ⊓ (koszulMap t).preimage (chains h Z))
  rw [Lin.Map.image_inf_preimage, inf_assoc, inf_of_le_right (b := (koszulMap t).ker) (Lin.Map.preimage_mono _ bot_le)] at y
  rw [sup_of_le_left a] at p
  simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right b] at p ⊢
  exact ⟨k, by linarith⟩

end SteinbergForms.Minors.Modules
