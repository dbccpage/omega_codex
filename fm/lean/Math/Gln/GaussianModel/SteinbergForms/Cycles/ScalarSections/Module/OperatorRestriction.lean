import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.HomModule
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.InjectivityOnForests
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.BranchesRoots
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryMapLaws

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Lam Function Filter Finset
open SteinbergRankThree (Bop)
open scoped ENNReal

variable {K : Lin} [Tensor K] {I : Type} [LinearOrder I] {U : I → Set Site} {f g : I → K.Map Unit Unit} {s : Finset I} {Y : K.Sub Unit}
  {N N' : I → K.Sub Unit} {v : Unit → K.M}

def chain (s : Finset I) (f : I → K.Map Unit Unit) : K.Map Unit Unit := (s.toList.map f).prod

theorem apply_mem_of_off {A} {f : K.Map Unit Unit} (h : (On A).HasMap f) (o : On Aᶜ Y) (m : v ∈ Y) : f v ∈ Y :=
  SteinbergRankThree.Picard.Modules.image_le_of_off h o disjoint_compl_right (Lin.Map.mem_image.2 ⟨v, m, rfl⟩)

variable (d : Pairwise fun i j => Disjoint (U i) (U j))
include d

section

variable (h : ∀ i, (On (U i)).HasMap (f i))
include h

theorem chain_insert {i} (n : i ∉ s) : chain (insert i s) f = f i * chain s f := by
  rw [chain, ((toList_insert n).map f).prod_eq' (List.pairwise_map.2 ((nodup_toList _).imp fun n => SteinbergRankThree.commute_of_indep (On.indep (h _) (h _) (d n))))]; rfl

omit [LinearOrder I] in
theorem commute_chain {i g} (n : i ∉ s) (o : (On (U i)).HasMap g) : Commute g (chain s f) := Commute.list_prod_right _ _ <|
  List.forall_mem_map.2 fun j m => SteinbergRankThree.commute_of_indep (On.indep o (h j) (d (ne_of_mem_of_not_mem (mem_toList.1 m) n).symm))

theorem chain_off (o : ∀ i ∈ s, On (U i)ᶜ Y) (m : v ∈ Y) : chain s f v ∈ Y := by
  induction s using Finset.induction with
  | empty => simpa [chain]
  | insert i s n ih => simpa [chain_insert d h n] using apply_mem_of_off (h i) (o i (by simp)) (ih (by grind))

theorem chain_erase {i} (m : i ∈ s) (v) : chain s f v = f i (chain (s.erase i) f v) := by
  rw [← Lin.Map.mul_apply, ← chain_insert d h (by simp), insert_erase m]

theorem chain_rest {i} (o : On (U i) Y) (m : v ∈ Y) : chain (s.erase i) f v ∈ Y := chain_off d h (fun _ m => On.compl o (d (ne_of_mem_erase m))) m

theorem chain_chain (k : ∀ i, (On (U i)).HasMap (g i)) (o : ∀ i, On (U i) (N i)) {p : I → Prop} [DecidablePred p]
    (e : ∀ i ∈ s, ∀ v ∈ N i, g i (f i v) = if p i then v else 0) (m : ∀ i ∈ s, v ∈ N i) : chain s g (chain s f v) = if ∀ i ∈ s, p i then v else 0 := by
  induction s using Finset.induction with
  | empty => simp [chain]
  | insert i s n ih =>
    rw [forall_mem_insert] at e m
    rw [chain_insert d h n, chain_insert d k n, commute_chain d k n (k i), Lin.Map.mul_apply, Lin.Map.mul_apply,
      e.1 _ (erase_eq_of_notMem n ▸ chain_rest d h (o i) m.1)]
    by_cases c : p i <;> simp [c, ih e.2 m.2]

end

variable [ValuedField K] [Fintype I]

theorem coh_le_multiCubeCohomologyDim {ρ : I → ℕ} (pos : 1 ≤ ρ) {X : I → ℕ → K.Map Unit Unit} (oX : ∀ i c, (On (U i)).HasMap (X i c)) (σ : ∀ i, Splitting K (ρ i) (X i) (U i))
    {W B A' B' : Finset I → K.Sub Unit} (off : ∀ s, ∀ i ∈ sᶜ, On (U i)ᶜ (W s) ∧ On (U i)ᶜ (B s)) (a : Monotone fun s => W s ⊓ sᶜ.inf fun i => (σ i).sum)
    (b : Monotone fun s => (W s ⊓ sᶜ.inf fun i => (σ i).sum) ⊓ B s)
    (a' : Stable (fun i c => after (X i c)) (into <| A' ·)) (b' : Stable (fun i c => after (X i c)) (into <| B' ·)) {e : ℝ}
    (h : ∀ s (c : I → ℕ), letI Y := W s ⊓ sᶜ.inf fun i => (σ i).Γ (c i)
      Y ≤ A' s ∧ Y ⊓ B s ≤ B' s ∧ (c ∈ box ρ s → exc (A' s) (B' s ⊔ Y) ≤ e ∧ exc (Y ⊓ B' s) (B s) ≤ e)) (k : ℕ) :
    .ofReal (Cube.coh (fun s => W s ⊓ sᶜ.inf fun i => (σ i).sum) B k) ≤
      multiCubeCohomologyDim ρ (fun i c => after (X i c)) (into <| A' ·) (into <| B' ·) k + 2 * (2 ^ Fintype.card I * ((∏ i, ρ i : ℕ) * .ofReal e)) := by
  let Y (s) (c : I → ℕ) := W s ⊓ sᶜ.inf fun i => (σ i).Γ (c i)
  let A (s) := into (W s ⊓ sᶜ.inf fun i => (σ i).sum)
  let Box (s : Finset I) := Fintype.piFinset fun i => range (if i ∈ s then 1 else ρ i)
  have eq (s) : box ρ s = Box s := by ext; simp [box, Box]
  let ψ (s : Finset I) : K.Map Unit Unit →ₗ[(Bop K)ᵐᵒᵖ] (I → ℕ) → K.Map Unit Unit := .pi fun c => after (chain sᶜ fun i => (σ i).π (c i))
  have oπ (c : I → ℕ) (i) := (σ i).on_π (c i); have ox (c : I → ℕ) (i) := oX i (c i)
  have oG (i) : On (U i) (σ i).sum := Class.finsetSup _ fun c _ => Class.relImage _ (oX i c) ((σ i).on_Γ c)
  have hψ (s f c v) : ψ s f c v = chain sᶜ (fun i => (σ i).π (c i)) (f v) := by simp [ψ]
  have mem {s f} (m : f ∈ A s) (c) : ψ s f c ∈ into (Y s c) := fun v => hψ .. ▸ ⟨chain_off d (oπ c) (fun i k => (off s i k).1) (m v).1,
    Lin.Sub.mem_finsetInf.2 fun i k => chain_erase d (oπ c) k _ ▸ (σ i).mem ..⟩
  have step {t : Finset I} {i v} (n : i ∈ t) (m : v ∈ (σ i).sum) (c : I → ℕ) :
      ∑ l ∈ range (ρ i), X i l (chain t (fun j => (σ j).π (update c i l j)) v) = chain (t.erase i) (fun j => (σ j).π (c j)) v := by
    refine .trans (sum_congr rfl fun l _ => ?_) ((σ i).right (chain_rest d (oπ c) (oG i) m))
    rw [chain_erase d (oπ _) n, update_self, chain, List.map_congr_left fun j m => by rw [update_of_ne (ne_of_mem_erase (mem_toList.1 m))]]; rfl
  have c₁ : IsCube 1 A := ⟨by simp, fun _ m => into_mono (a (subset_insert ..)) m⟩
  have c₂ : IsCube 1 fun s => into ((W s ⊓ sᶜ.inf fun i => (σ i).sum) ⊓ B s) := ⟨by simp, fun _ m => into_mono (b (subset_insert ..)) m⟩
  have hom := IsHom.exact (f := ψ) 1 ⟨c₁.stable, c₂.stable, (a'.top ρ).stable, (b'.bot ρ).stable, fun m c _ => into_mono (h _ c).1 (mem m c),
    fun m z c _ v => (h _ c).2.1 ⟨mem m c v, hψ .. ▸ chain_off d (oπ c) (fun i k => (off _ i k).2) (z v).2⟩, fun s _ i n f m c _ v => by
      simp [hψ, step (mem_compl.2 n) (Lin.Sub.mem_finsetInf.1 (m v).2 i (mem_compl.2 n))]⟩ k |>.1
  rw [← multiCubeCohomologyDim_one c₁ c₂, ← multiCubeCohomologyDim_one (a'.top ρ) (b'.bot ρ), add_assoc] at hom
  have count {M} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] {x k} {Z Z' : Finset I → ComplexSubmodule K M} {P Q : Finset I → (I → ℕ) → K.Sub Unit}
      (small : ∀ s, ∀ c ∈ box ρ s, exc (P s c) (Q s c) ≤ e)
      (l : ∀ s, quot (Z s) (Z' s) ≤ quot (.pi .univ (into <| P s ·)) (.pi (Box s) (into <| Q s ·))) :
      multiCubeCohomologyDim 1 x Z Z' k ≤ 2 ^ Fintype.card I * ((∏ i, ρ i : ℕ) * .ofReal e) := by
    refine (multiCubeCohomologyDim_le ..).trans ((sum_le_sum_of_subset (subset_univ _)).trans ((sum_le_card_nsmul _ _ ((∏ i, ρ i : ℕ) * ENNReal.ofReal e) fun s _ => ?_).trans (by simp)))
    grw [l, quot_pi_le, sum_le_card_nsmul _ _ (.ofReal e) fun c m => (quot_into ..).trans (ENNReal.ofReal_le_ofReal (small s c (eq s ▸ m)))]
    simp only [Pi.one_apply, prod_const_one, Nat.cast_one, one_mul, nsmul_eq_mul, Box, Fintype.card_piFinset, card_range]
    gcongr with i; split; exacts [pos i, le_rfl]
  rw [two_mul, ← Cube.coh_inf a]
  refine (coh_le_cubeCohomDim_into ..).trans (hom.trans (add_le_add le_rfl (add_le_add (count (fun s c m => ((h s c).2.2 m).1) fun s => quot_mono le_rfl fun f m => ?_)
    (count (fun s c m => ((h s c).2.2 m).2) fun s => ?_))))
  · have ex (c) : ∃ g ∈ into (Y s c), c ∈ Box s → f c - g ∈ into (B' s) := by
      by_cases k : c ∈ Box s
      · obtain ⟨y, p, z, q, e⟩ := Submodule.mem_sup.1 (into_sup _ _ (m c k)); exact ⟨z, q, fun _ => by simpa [← e]⟩
      · exact ⟨0, by simp [k]⟩
    choose g p q using ex
    have p' (c v) := Lin.Sub.mem_finsetInf.1 (p c v).2
    have lt {c i} (m : c ∈ Box s) (k : i ∈ sᶜ) : c i < ρ i := by simpa [mem_compl.1 k] using Fintype.mem_piFinset.1 m i
    refine mem_sup_map.2 ⟨∑ c ∈ Box s, chain sᶜ (fun i => X i (c i)) * g c, Submodule.sum_mem _ fun c m v => ?_, fun c m v => ?_⟩
    · rw [Lin.Map.mul_apply]
      exact ⟨chain_off d (ox c) (fun i k => (off s i k).1) (p c v).1, Lin.Sub.mem_finsetInf.2 fun i k => le_sup (f := fun c => (X i c).image ((σ i).Γ c))
        (mem_range.2 (lt m k)) (Lin.Map.mem_image.2 ⟨_, chain_rest d (ox c) ((σ i).on_Γ _) (p' c v i k), (chain_erase d (ox c) k _).symm⟩)⟩
    rw [eq] at m
    convert q c m v using 1
    simp only [Pi.sub_apply, Lin.Map.sub_apply, hψ, Lin.Map.sum_apply, map_sum (chain _ _), Lin.Map.mul_apply]
    rw [sum_congr rfl fun l n => chain_chain d (ox l) (oπ c) (fun i => (σ i).on_Γ (l i)) (fun i k _ => (σ i).left (lt m k) (lt n k)) (p' l v),
      sum_eq_single_of_mem c m fun l n ne => ?_, ite_eq_left fun _ _ => rfl]
    refine ite_eq_right fun e => ne (funext fun i => ?_)
    have := Fintype.mem_piFinset.1 m i; have := Fintype.mem_piFinset.1 n i
    by_cases k : i ∈ s
    exacts [by simp_all only [ite_true, range_one, mem_singleton], (e i (mem_compl.2 k)).symm]
  refine quot_le_of_injective (.pi fun c => if c ∈ Box s then .proj c ∘ₗ ψ s else 0) (fun f m c _ => ?_) fun f m z v => ?_
  · rw [LinearMap.pi_apply]; split
    exacts [fun v => ⟨mem m.1 c v, m.2 c (eq s ▸ ‹c ∈ Box s›) v⟩, zero_mem _]
  have z (c) (k : c ∈ Box s) : chain sᶜ (fun i => (σ i).π (c i)) (f v) ∈ B s := by simpa [k, hψ] using z c k v
  suffices ∀ t ⊆ sᶜ, (∀ c ∈ Box s, chain t (fun i => (σ i).π (c i)) (f v) ∈ B s) → f v ∈ B s from ⟨m.1 v, this _ le_rfl z⟩
  intro t
  induction t using Finset.induction with intro l z
  | empty => simpa [chain] using z 0 (Fintype.mem_piFinset.2 fun i => mem_range.2 (by split; exacts [one_pos, pos i]))
  | insert i t n ih =>
    rw [insert_subset_iff] at l
    refine ih l.2 fun c k => ?_
    rw [← erase_insert n, ← step (mem_insert_self i t) (Lin.Sub.mem_finsetInf.1 (m.1 v).2 i l.1)]
    refine sum_mem fun j p => apply_mem_of_off (oX i j) (off s i l.1).2 (z _ (Fintype.mem_piFinset.2 fun u => ?_))
    obtain rfl | ne := eq_or_ne u i
    exacts [by simpa [mem_compl.1 l.1] using p, update_of_ne ne j c ▸ Fintype.mem_piFinset.1 k u]

end SteinbergForms.Scalar
