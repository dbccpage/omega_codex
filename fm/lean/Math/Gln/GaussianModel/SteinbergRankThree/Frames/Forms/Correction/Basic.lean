import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Ranks

noncomputable section

namespace SteinbergRankThree.Correction
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Lin.Map Maass Including

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {X Y Z A B Q U U' N N' : Ω.Sub Unit} {S S' : Set Site}

section
variable {f g : Ω.Map Unit Unit}

theorem excess_eq_add_excess_inf₂ (l : A ≤ B) (Z) : exc Z A = exc Z B + exc (Z ⊓ B) A := by
  simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l]; ring

theorem excess_sup_eq_add₇ (X Y A : Ω.Sub Unit) : exc (X ⊔ Y) A = exc X A + exc Y (X ⊔ A) := by
  simp only [exc, sup_assoc, sup_left_comm]; ring

theorem excess_le_of_le_sup₂ (l : X ≤ Y ⊔ A) : exc X A ≤ exc Y A := sub_le_sub_right (rk_mono (sup_le l le_sup_right)) _

theorem excess_sup_eq_sub_of_le (l : X ≤ Y) (A) : exc Y (X ⊔ A) = exc Y A - exc X A := by
  have := excess_sup_eq_add₇ X Y A; rw [sup_eq_right.2 l] at this; linarith

theorem sup_inf_sup (x : Indep X Q) (y : Indep Y Q) : (Q ⊔ X) ⊓ (Q ⊔ Y) = Q ⊔ X ⊓ Y := by
  simpa [sup_comm] using (inf_sup_pow x y).symm

theorem inf_sup_le (x : Indep X Q) (y : Indep Y Q) : X ⊓ (Y ⊔ Q) ≤ X ⊓ Y ⊔ Q := by
  rw [sup_comm, sup_comm _ Q, ← sup_inf_sup x y]; exact inf_le_inf_right _ le_sup_right

theorem apply_mem (i : Indep f.graph B) {x} (m : x ∈ B) : f x ∈ B := mem_preimage.1 (le_preimage i m)

theorem image_inf (i : Indep f.graph Q) (j : Indep X Q) : f.image (X ⊓ Q) = f.image X ⊓ Q := by
  refine eq_of_le_of_rk_le (le_inf (f.image_mono inf_le_left) (image_le_iff.2 (inf_le_right.trans (le_preimage i)))) ?_
  obtain ⟨S, a, b⟩ := j.inf_left (show Indep (f.preimage ⊥) Q by sites)
  rw [Indep.rk_inf (by sites), rk_image, rk_image, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, j.rk_inf, (On.indep_compl a b).rk_inf]
  ring_nf; rfl

theorem apply_comm (i : Indep f.graph g.graph) (x) : f (g x) = g (f x) := by
  obtain ⟨z, m, e⟩ := (map_tens i .fst).le (x := fun p => Sum.elim x (g x) p.2) (by simp [mem_graph])
  simp only [SetLike.mem_coe, mem_group, mem_tens, mem_graph] at m
  replace e u v : z (.inl u, v) = Sum.elim x (g x) v := by simpa using congrFun e (u, v)
  simp only [e] at m
  exact (m.1 (.inr ())).trans ((congrArg _ (m.1 (.inl ()))).trans (m.2 (.inr ()))).symm

end

variable (k) in
structure Chain where
  n : ℕ
  R : Set Site
  (T K : ℕ → Ω.Sub Unit)
  ρ : ℝ
  Scalar : ℕ → (ℕ → Ω.Map Unit Unit) → Prop
  q : ℕ → Ω.Map Unit Unit
  rich : k.Rich
  countable : R.Countable
  pos : 0 < ρ
  const_T (i) : k (T i)
  kernelCondition₂ (i) : old k (K i)
  on_T (i) : On R (T i)
  on_K (i) : On R (K i)
  le (i) : K i ≤ T i
  rank {i} : i ≤ n → exc (T i) (K i) = ρ
  scalar_q : Scalar 1 q
  const {d x} : Scalar d x → ∀ i, k (x i).graph
  on_sites {d x} : Scalar d x → ∀ i, On R (x i).graph
  mem_T {d x i f} : Scalar d x → i + d ≤ n → f ∈ T i → x i f ∈ T (i + d)
  mem_K {d x i f} : Scalar d x → i + d ≤ n → f ∈ K i → x i f ∈ K (i + d)
  comm {d e x y i f} : Scalar d x → Scalar e y → i + d + e ≤ n → f ∈ T i → y (i + d) (x i f) = x (i + e) (y i f)
  onto {i} : i < n → T (i + 1) ≤ (q i).image (T i) ⊔ K (i + 1)

namespace Chain
variable (c : Chain k)

theorem excess_chain_eq_mul {i} (l : i ≤ c.n) (n : On c.Rᶜ N) (a : On c.Rᶜ A) : exc (c.T i ⊓ N) (c.K i ⊔ A) = c.ρ * exc N A := by
  rw [excess_inf_sup_of_on_compl₂ (c.on_T i) (c.on_K i) n a, c.rank l]

structure Form (S : Set Site) (d : ℕ) (U N : Ω.Sub Unit) (F : ℕ → Ω.Map Unit Unit) : Prop where
  const (i) : k (F i).graph
  on_sites (i) : On (c.R ∪ S) (F i).graph
  mem_T {i f} : i + d ≤ c.n → f ∈ c.T i → f ∈ U → F i f ∈ c.T (i + d)
  mem {i f} : i + d ≤ c.n → f ∈ c.T i → f ∈ U → F i f ∈ N
  mem_K {i f} : i + d ≤ c.n → f ∈ c.K i → f ∈ U → F i f ∈ c.K (i + d)
  comm {e x i f} : c.Scalar e x → i + e + d ≤ c.n → f ∈ c.T i → f ∈ U → F (i + e) (x i f) = x (i + d) (F i f)

variable {d e i : ℕ} {F G x : ℕ → Ω.Map Unit Unit} {f : Ω.Map Unit Unit}

theorem form_scalar (s : c.Scalar d x) (o : On c.Rᶜ U) : c.Form S d U U x where
  const := c.const s
  on_sites i := On.inl (c.on_sites s i)
  mem_T l m _ := c.mem_T s l m
  mem _ _ := apply_mem (On.indep_compl (c.on_sites s _) o)
  mem_K l m _ := c.mem_K s l m
  comm t l m _ := c.comm t s l m

theorem form_const (h : k f.graph) (o : On S f.graph) (d : Disjoint c.R S) (l : f.image U ≤ N) : c.Form S 0 U N fun _ => f where
  const _ := h
  on_sites _ := On.inr o
  mem_T _ m _ := apply_mem (On.indep o (c.on_T _) d.symm) m
  mem _ _ m := l (mem_image.2 ⟨_, m, rfl⟩)
  mem_K _ m _ := apply_mem (On.indep o (c.on_K _) d.symm) m
  comm t _ _ _ := apply_comm (On.indep o (c.on_sites t _) d.symm) _

namespace Form
variable {c} (h : c.Form S d U N F)
include h

theorem mono (s : S ⊆ S') (u : U' ≤ U) (n : N ≤ N') : c.Form S' d U' N' F :=
  ⟨h.const, fun i => by sites [h.on_sites i], fun l a b => h.mem_T l a (u b), fun l a b => n (h.mem l a (u b)), fun l a b => h.mem_K l a (u b),
    fun t l a b => h.comm t l a (u b)⟩

theorem times (o : On (c.R ∪ S)ᶜ Q) : c.Form S d (U ⊓ Q) (N ⊓ Q) F :=
  { h.mono le_rfl inf_le_left le_rfl with mem l a b := ⟨h.mem l a b.1, apply_mem (On.indep_compl (h.on_sites _) o) b.2⟩ }

theorem comp (g : c.Form S e N N' G) : c.Form S (d + e) U N' fun i => G (i + d) * F i where
  const _ := Class.HasMap.comp (g.const _) (h.const _)
  on_sites _ := Class.HasMap.comp (g.on_sites _) (h.on_sites _)
  mem_T l a b := add_assoc _ d e ▸ g.mem_T (by omega) (h.mem_T (by omega) a b) (h.mem (by omega) a b)
  mem l a b := g.mem (by omega) (h.mem_T (by omega) a b) (h.mem (by omega) a b)
  mem_K l a b := add_assoc _ d e ▸ g.mem_K (by omega) (h.mem_K (by omega) a b) (h.mem (by omega) (c.le _ a) b)
  comm {j x i f} t l a b := by
    rw [Lin.Map.mul_apply, h.comm t (by omega) a b, add_right_comm, g.comm t (by omega) (h.mem_T (by omega) a b) (h.mem (by omega) a b), add_assoc]; rfl

theorem add (g : c.Form S d U N G) : c.Form S d U N fun i => F i + G i :=
  ⟨fun i => Class.HasMap.add (h.const i) (g.const i), fun i => Class.HasMap.add (h.on_sites i) (g.on_sites i),
    fun l a b => add_mem (h.mem_T l a b) (g.mem_T l a b), fun l a b => add_mem (h.mem l a b) (g.mem l a b),
    fun l a b => add_mem (h.mem_K l a b) (g.mem_K l a b), fun t l a b => by simp [h.comm t l a b, g.comm t l a b]⟩

theorem sub (g : c.Form S d U N G) : c.Form S d U N fun i => F i - G i :=
  ⟨fun i => Class.HasMap.sub (h.const i) (g.const i), fun i => Class.HasMap.sub (h.on_sites i) (g.on_sites i),
    fun l a b => sub_mem (h.mem_T l a b) (g.mem_T l a b), fun l a b => sub_mem (h.mem l a b) (g.mem l a b),
    fun l a b => sub_mem (h.mem_K l a b) (g.mem_K l a b), fun t l a b => by simp [h.comm t l a b, g.comm t l a b]⟩

theorem copy {g : Equiv.Perm Site} (r : ∀ s ∈ c.R, g s = s) : c.Form (g '' S) d (perm g U) (perm g N) fun i => (perm g).onMap (F i) := by
  have key {X Y : Ω.Sub Unit} {f : Ω.Map Unit Unit} (o : On c.R X) (l : ∀ y ∈ X, y ∈ U → f y ∈ Y) {y} (a : y ∈ X) (b : y ∈ perm g U) :
      (perm g).onMap f y ∈ perm g Y := by
    have := (perm g).le_iff.2 (show X ⊓ U ≤ f.preimage Y from fun y m => mem_preimage.2 (l y m.1 m.2))
    rw [Hom.map_inf, On.fixed o r, Hom.map_preimage] at this
    exact mem_preimage.1 (this ⟨a, b⟩)
  refine ⟨fun i => ?_, fun i => ?_, fun l a b => ?_, fun l => key (c.on_T _) fun _ => h.mem l, fun l a b => ?_, @fun e x i f s l a b => ?_⟩
  · simpa only [Hom.map_graph] using k.perm_mem g (h.const i)
  · simpa only [Hom.map_graph] using On.copy (h.on_sites i) r
  · exact On.fixed (c.on_T _) r ▸ key (c.on_T _) (fun _ => h.mem_T l) a b
  · exact On.fixed (c.on_K _) r ▸ key (c.on_K _) (fun _ => h.mem_K l) a b
  have fix j : (perm g).onMap (x j) = x j := graph_injective (by simpa only [Hom.map_graph] using On.fixed (c.on_sites s j) r)
  simpa [fix, sub_eq_zero] using key (f := F (i + e) * x i - x (i + d) * F i) (Y := ⊥) (c.on_T _) (fun _ a b => by simp [h.comm s l a b]) a b

theorem image_le (l : i + d ≤ c.n) (x : X ≤ c.T i) : (F i).image (X ⊓ U) ≤ c.T (i + d) ⊓ N :=
  image_le_iff.2 fun _ m => mem_preimage.2 ⟨h.mem_T l (x m.1) m.2, h.mem l (x m.1) m.2⟩

theorem image_K (l : i + d ≤ c.n) (o : On S U) (a : On (c.R ∪ S)ᶜ A) (x : X ≤ c.K i ⊔ A) : (F i).image (X ⊓ U) ≤ c.K (i + d) ⊔ A := by
  rw [image_le_iff, preimage_sup (by sites [h.on_sites i]) (by sites [c.on_K (i + d)]), inf_comm]
  exact (inf_le_inf_left _ x).trans <| (inf_sup_le (by sites) (by sites [c.on_K i])).trans <|
    sup_le_sup_right (fun _ m => mem_preimage.2 (h.mem_K l m.2 m.1)) _

theorem image_comm (s : c.Scalar e x) (l : i + e + d ≤ c.n) (t : X ≤ c.T i) (u : X ≤ U) :
    (F (i + e)).image ((x i).image X) = (x (i + d)).image ((F i).image X) := by
  ext; simp only [← image_comp, mem_image]
  exact exists_congr fun f => and_congr_right fun m => by simp [h.comm s l (t m) (u m)]

end Form
end SteinbergRankThree.Correction.Chain
