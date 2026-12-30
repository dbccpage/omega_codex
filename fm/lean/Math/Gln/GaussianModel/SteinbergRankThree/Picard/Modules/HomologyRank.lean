import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.BranchesRoots

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Lin.Sub Finset

noncomputable section

variable {Ω : Lin} {h : ℕ} (t : ℕ → Fin h → Ω.Map Unit Unit) (N Z : ℕ → Ω.Sub Unit)

def koszulMap : Ω.Map (Finset (Fin h) × Unit) (Finset (Fin h) × Unit) :=
  .matrix fun I J => ∑ c ∈ I, if I.erase c = J then (-1 : ℤ) ^ #(I.filter (· < c)) • t #J c else 0

variable (h) in
def chains : Ω.Sub (Finset (Fin h) × Unit) := .pi fun I => N #I

theorem koszulMap_apply (x I) : (fun i => koszulMap t x (I, i)) = koszul t (fun I i => x (I, i)) I := by
  have e {α : Type} (s : Finset α) (f : α → Ω.Map Unit Unit) (y) : (∑ c ∈ s, f c) y = ∑ c ∈ s, f c y :=
    map_sum (AddMonoidHom.mk' (fun f : Ω.Map Unit Unit => f y) (by simp)) ..
  ext i
  simp only [koszulMap, koszul, Lin.Map.matrix_apply, e, Finset.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => by rw [Fintype.sum_eq_single (I.erase c) fun J n => by simp [n.symm]]; simp only [↓reduceIte, Lin.Map.zsmul_apply]

variable [Tensor Ω]

def defect : ℝ := exc (chains h N ⊓ (koszulMap t).preimage (chains h Z)) ((koszulMap t).image (chains h N) ⊔ chains h Z)

variable {t N Z} {Z' : ℕ → Ω.Sub Unit} {ε : ℝ} {R R' : Set Site} {Q : Ω.Sub Unit}

theorem Exact.defect_le (x : Exact t N Z ε) : defect t N Z ≤ ε := by
  obtain ⟨R, l, x⟩ := x
  let R' : Ω.Sub (Finset (Fin h) × Unit) := R.reindex (Equiv.prodPUnit _).symm
  have : chains h N ⊓ (koszulMap t).preimage (chains h Z) ≤ R' ⊔ ((koszulMap t).image (chains h N) ⊔ chains h Z) := fun f ⟨a, b⟩ => by
    obtain ⟨g, r, m, k⟩ := x (fun I i => f (I, i)) (Lin.Sub.mem_pi.1 a) fun I => koszulMap_apply t f I ▸ Lin.Sub.mem_pi.1 (Lin.Map.mem_preimage.1 b) I
    refine Lin.Sub.mem_sup.2 ⟨fun p => r p.1, by simpa [R', Function.comp_def], _, Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨fun p => g p.1 p.2,
      Lin.Sub.mem_pi.2 fun I => (k I).1, rfl⟩, f - koszulMap t (fun p => g p.1 p.2) - fun p => r p.1, Lin.Sub.mem_pi.2 fun I => ?_, rfl⟩, by abel⟩
    have := (k I).2
    rwa [← koszulMap_apply t (fun p => g p.1 p.2)] at this
  grw [defect, this, excess_sup_le₂, excess_self₃, add_zero, excess_le_rk₂]; simpa [R']

theorem defect_inf_le (o : ∀ a < h, ∀ c, On R (t a c).graph) (n : ∀ a, On R (N a)) (z : ∀ a, On R (Z a)) (q : On R' Q) (d : Disjoint R R') :
    defect t (N · ⊓ Q) Z ≤ defect t N Z * rk Q := by
  have k : On R (koszulMap t).graph := Class.HasMap.matrix fun I J => sum_induction _ _ (fun _ _ => .add) (by simp) fun c m => by
    split
    · exact Class.HasMap.zsmul (o _ (‹_ = J› ▸ (card_erase_lt_of_mem m).trans_le (card_finset_fin_le I)) c) _
    · simp
  have a : On R (chains h N) := Class.pi _ fun _ => n _
  have b : On R (chains h Z) := Class.pi _ fun _ => z _
  have e : chains h (N · ⊓ Q) = chains h N ⊓ Q.pow _ := by ext; simp [chains, forall_and, Unique.forall_iff]
  unfold defect
  rw [e]
  generalize koszulMap t = K, chains h N = A, chains h Z = B at *
  have i : On R (K.image A) := Class.relImage _ k a
  have j : On R (K.preimage B) := Class.relPreimage _ k b
  rw [← excess_inf_pow₃ (On.indep (Class.inf _ a j) q d) (On.indep (Class.sup _ i b) q d),
    sup_inf_pow (On.indep i q d) (On.indep b q d)]
  refine excess_mono₃ (inf_right_comm ..).le (sup_le_sup ?_ inf_le_left)
  exact (map_inf_pow (f := .snd) (On.indep (Class.inf _ (Class.comap _ (f := .fst) a) k) q d)).ge.trans
    (Lin.Sub.map_mono _ fun x ⟨⟨a, b⟩, c⟩ => ⟨⟨a, mem_pow.2 fun i => by simpa using mem_pow.1 c (.inl i)⟩, b⟩)


end

end SteinbergRankThree.Picard.Modules
