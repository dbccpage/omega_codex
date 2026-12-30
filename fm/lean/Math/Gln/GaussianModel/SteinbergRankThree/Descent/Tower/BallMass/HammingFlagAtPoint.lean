import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.Hamming
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Matrix.SubmoduleLattice
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Proportions

namespace SteinbergRankThree.Descent.Tower.Mass
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset
open RankTwoForms (SubsystemClass subsystemClassMk Spot)
open RankTwoForms.SubsystemClass RankTwoForms.SubsystemClass.Blocks

variable {Ω L : Lin} [Tensor Ω] [Tensor L] {k F : SubField Ω} {ψ : Spot k F L} {Z N A B : Ω.Sub Unit} {S T U : Set Site} {g : ℕ → Perm Site} {m r s : ℕ}

theorem finsetInf_sup {α : Type} {u : Finset α} {P : α → L.Sub Unit} (h : ∀ a ∈ u, ψ.Keeps U (P a)) (b : F B) (o : On (U ∪ ψ.sites)ᶜ B) :
    u.inf P ⊔ ψ B = u.inf (P · ⊔ ψ B) := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons a u _ ih => rw [forall_mem_cons] at h; rw [inf_cons, inf_cons, h.1.inf_sup (.finsetInf h.2) b o, ih h.2]

variable (ψ) in
abbrev dom : Class Ω := F.toClass ⊓ On ψ.sitesᶜ

theorem value_top : ψ (⊤ : Ω.Sub Unit) = ⊤ := by simp [ψ.const (ι := Unit) k.top (Class.top _)]

section
variable (a : dom ψ A) (b : dom ψ B)
include a b

theorem value_inf (o : On U A) (o' : On Uᶜ B) : ψ (A ⊓ B) = ψ A ⊓ ψ B := ψ.map_inf_of_indep a.1 b.1 a.2 b.2 (On.indep_compl o o')

theorem value_sup (o : On U A) (o' : On Uᶜ B) : ψ (A ⊔ B) = ψ B ⊔ ψ A := (ψ.map_sup_of_indep a.1 b.1 a.2 b.2 (On.indep_compl o o')).trans (sup_comm ..)

theorem le_value_sup : ψ A ⊔ ψ B ≤ ψ (A ⊔ B) := sup_le (ψ.spec.mono a (Class.sup _ a b) le_sup_left) (ψ.spec.mono b (Class.sup _ a b) le_sup_right)

end

section
variable (p : Copies S T g) (d : ∀ i, Disjoint ψ.sites (g i '' T)) (b : F B ∧ On T B)

include p in
theorem pow_card (z : On T Z) (n : On T N) (b : On T B) (u : Finset ℕ) :
    subsystemClassMk Z N B ^ #u = subsystemClassMk (u.inf fun i => perm (g i) Z) (u.inf fun i => perm (g i) N) (u.sup fun i => perm (g i) B) := by
  induction u using Finset.cons_induction with
  | empty => rfl
  | cons i u e h =>
    rw [card_cons, pow_succ', h, ← RankTwoForms.subsystemClassMk_perm (g i), RankTwoForms.subsystemClassMk_mul (On.image z _) (On.image n _) (On.image b _) (Class.finsetInf _ (off p e z))
      (Class.finsetInf _ (off p e n)) (Class.finsetSup _ (off p e b)), inf_cons, inf_cons, sup_cons]

include p in
theorem kernel_le (n : On T N) (b : On T B) (u : Finset ℕ) :
    u.inf (fun i => perm (g i) N) ⊓ u.sup (fun i => perm (g i) B) ≤ u.sup fun i => perm (g i) (N ⊓ B) := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons i u e h =>
    rw [inf_cons, sup_cons, sup_cons, Hom.map_inf, kernel_inf_sup (On.image n _) (On.image b _) (Class.finsetInf _ (off p e n)) (Class.finsetSup _ (off p e b))]
    exact sup_le_sup inf_le_left (inf_le_right.trans h)

include d b

theorem dom_copy (i) : dom ψ (perm (g i) B) := ⟨F.perm_mem _ b.1, On.compl (On.image b.2 _) (d i)⟩

theorem fresh (i) : On ((g i '' T)ᶜ ∪ ψ.sites)ᶜ (perm (g i) B) := On.compl (On.image b.2 _) (disjoint_compl_left.union_left (d i))

include p

theorem inf_sup_le (u : Finset ℕ) (l : m + s ≤ #u + 1) :
    (u.powersetCard m).inf (fun t => ψ (t.sup fun i => perm (g i) B)) ≤ ψ (atLeast u (fun i => perm (g i) B) s) := by
  have f := dom_copy d b
  have zero : ψ (⊥ : Ω.Sub Unit) = ⊥ := by simp [ψ.const (ι := Unit) (Class.bot _) (Class.bot _)]
  induction u using Finset.induction generalizing m s with
  | empty => obtain rfl | rfl : m = 0 ∨ s = 0 := (by simp at l; omega) <;> simp [value_top, zero]
  | insert i u e ih =>
    rcases m with - | m; · simp [zero]
    rcases s with - | s; · simp [value_top]
    rw [card_insert_of_notMem e] at l
    have o := off p e b.2
    have w (s) : dom ψ (atLeast u (fun i => perm (g i) B) s) := Class.atLeast _ fun i _ => f i
    have v (t : Finset ℕ) : dom ψ (t.sup fun i => perm (g i) B) := Class.finsetSup _ fun i _ => f i
    have v' (t) (h : t ∈ u.powersetCard m) := Class.finsetSup _ fun j l => o j ((mem_powersetCard.1 h).1 l)
    have key := (finsetInf_sup (fun t h => ψ.keeps_value (v t).1 (v t).2 (v' t h)) (f i).1 (fresh d b i)).ge
    rw [powersetCard_succ_insert e, inf_union, inf_image, inf_congr (s₁ := u.powersetCard m) rfl fun t h => by
        rw [Function.comp, sup_insert, value_sup (f i) (v t) (On.image b.2 _) (v' t h)],
      atLeast_insert_indep e fun j h => (On.indep_compl (On.image b.2 _) (o j h)).symm]
    grw [key, @ih (m + 1) s (by omega), @ih m (s + 1) (by omega), ← le_value_sup (w _) (Class.inf _ (w _) (f i)), inf_comm (atLeast ..),
      value_inf (f i) (w s) (On.image b.2 _) (Class.atLeast _ o), inf_comm, sup_inf_assoc_of_le _ (ψ.spec.mono (w _) (w s) (atLeast_antitone _ _ s.le_succ))]

theorem le_value_words (n : F N ∧ On T N) (l : B ≤ N) (u : Finset ℕ) :
    ψ (u.inf fun i => perm (g i) N) ⊓ ψ (atLeast u (fun i => perm (g i) B) s) ≤ ψ (words g B N u s) := by
  have f := dom_copy d b; have f' := dom_copy d n
  induction u using Finset.induction generalizing s with
  | empty => simp [words]
  | insert i u e ih =>
    rcases s with - | s; · simp [words]
    have o := off p e b.2; have o' := Class.finsetInf _ (off p e n.2)
    have w (u s) : dom ψ (atLeast u (fun i => perm (g i) B) s) := Class.atLeast _ fun i _ => f i
    have v : dom ψ (u.inf fun i => perm (g i) N) := Class.finsetInf _ fun i _ => f' i
    have x (s) : dom ψ (words g B N u s) := Class.inf _ v (w u s)
    have anti := atLeast_antitone u (fun i => perm (g i) B) s.le_succ
    have eq := atLeast_insert_indep (k := s) (B := fun i => perm (g i) B) e fun j h => (On.indep_compl (On.image b.2 _) (o j h)).symm
    have h₁ := ψ.spec.mono (w (insert i u) (s + 1)) (w u s) (eq.trans_le (sup_le anti inf_le_left))
    have h₂ := (ψ.spec.mono (w (insert i u) (s + 1)) (Class.sup _ (f i) (w u (s + 1))) (eq.trans_le (by order))).trans_eq
      (value_sup (f i) (w ..) (On.image b.2 _) (Class.atLeast _ o))
    have h₃ := ((ψ.keeps_value v.1 v.2 o').inf_sup (ψ.keeps_value (w u (s + 1)).1 (w ..).2 (Class.atLeast _ o)) (f i).1 (fresh d b i)).ge.trans
      (sup_le_sup_right ih _)
    have h₄ := ψ.spec.mono (x (s + 1)) (x s) (inf_le_inf_left _ anti)
    have h₅ := ψ.spec.mono (f i) (f' i) (by simpa)
    rw [words_insert p e b.2 n.2 l, inf_insert, value_inf (f' i) v (On.image n.2 _) o']
    refine le_trans ?_ (le_value_sup (Class.inf _ (f i) (x _)) (Class.inf _ (f' i) (x _)))
    rw [value_inf (f i) (x _) (On.image b.2 _) (words_off p e b.2 n.2 _), value_inf (f' i) (x _) (On.image n.2 _) (words_off p e b.2 n.2 _),
      inf_comm _ (ψ (words g B N u (s + 1))), ← sup_inf_assoc_of_le _ (inf_le_left.trans h₅), sup_comm, ← sup_inf_assoc_of_le _ h₄]
    exact le_inf (le_inf ((inf_le_inf (inf_le_right.trans le_sup_left) h₂).trans h₃) ((inf_le_inf inf_le_right h₁).trans ih)) (inf_le_left.trans inf_le_left)

end

theorem share_hamming_le (x : (subsystemClassMk Z N A).Over k F) (y : (subsystemClassMk Z N B).Over k F) (h : ψ.share (subsystemClassMk Z N B ^ m) = 0) (l : m + s ≤ r + 1) (q : ℕ) :
    ψ.share ((subsystemClassMk Z N A).hamming q r) ≤ binTail (subsystemClassMk (N ⊓ B) N A).share q s := by
  obtain ⟨kz, -, kn, fa, pos⟩ := over_subsystemClassMk.1 x
  have fb := F.inf (ψ.le kn) (over_subsystemClassMk.1 y).2.2.2.1
  obtain ⟨T, t, z, n, a, b⟩ := Site.exists_large ((eventually_on Z).and ((eventually_on N).and ((eventually_on A).and (eventually_on B))))
  obtain ⟨g, p, d⟩ := exists_copies ℕ Set.countable_empty t ψ.countable (Set.empty_disjoint _)
  have o := Class.inf _ n b
  have dz (u : Finset ℕ) (i) (_ : i ∈ u) := dom_copy d ⟨ψ.le kz, z⟩ i
  have db (u : Finset ℕ) (i) (_ : i ∈ u) := dom_copy d ⟨fb, o⟩ i
  have dn (u : Finset ℕ) := Class.finsetInf (s := u) _ fun i _ => dom_copy d ⟨ψ.le kn, n⟩ i
  have da {A} (a : F A ∧ On T A) (u : Finset ℕ) := Class.finsetSup (s := u) _ fun i _ => dom_copy d a i
  have zero (u : Finset ℕ) (e : #u = m) : ψ (u.inf fun i => perm (g i) Z) ≤ ψ (u.sup fun i => perm (g i) (N ⊓ B)) := by
    have w := y.pow m
    have f := da ⟨(over_subsystemClassMk.1 y).2.2.2.1, b⟩ u
    rw [← e, pow_card p z n b] at h w
    refine le_trans (excess_eq_zero₂.1 ?_) (ψ.spec.mono (Class.inf _ (dn u) f) (Class.finsetSup _ (db u)) (kernel_le p n b u))
    rw [← ψ.mul_share w (Class.finsetInf _ (dz u)).2 (dn u).2 f.2, h, mul_zero]
  have move : ψ (atLeast (range q) (fun i => perm (g i) Z) r) ≤ ψ (atLeast (range q) (fun i => perm (g i) (N ⊓ B)) s) := by
    have c (u : Finset ℕ) : k (u.inf fun i => perm (g i) Z) := Class.finsetInf _ fun i _ => k.perm_mem _ kz
    rw [ψ.const (Class.atLeast _ fun i _ => k.perm_mem _ kz) (Class.atLeast _ (dz _)).2, atLeast, ψ.base.map_finsetSup fun u _ => c u]
    refine Finset.sup_le fun u i => ?_
    obtain ⟨i, e⟩ := mem_powersetCard.1 i
    rw [← ψ.const (c u) (Class.finsetInf _ (dz u)).2]
    refine le_trans (Finset.le_inf fun v j => ?_) ((inf_sup_le p d ⟨fb, o⟩ u (e ▸ l)).trans
      (ψ.spec.mono (Class.atLeast _ (db _)) (Class.atLeast _ (db _)) (atLeast_mono i (fun _ _ => le_rfl) _)))
    exact (ψ.spec.mono (Class.finsetInf _ (dz u)) (Class.finsetInf _ (dz v)) (inf_mono (mem_powersetCard.1 j).1)).trans (zero v (mem_powersetCard.1 j).2)
  have w := x.hamming q r
  have dw := Class.inf _ (dn (range q)) (Class.atLeast (k := r) _ (dz (range q)))
  have dv := Class.inf _ (dn (range q)) (Class.atLeast (k := s) _ (db (range q)))
  have dk := Class.inf _ (dn (range q)) (da ⟨fa, a⟩ (range q))
  rw [← Over.share_hamming (k := F) (F := F) (over_subsystemClassMk.2 ⟨fb, inf_le_left, ψ.le kn, fa, pos⟩), RankTwoForms.SubsystemClass.hamming_eq p o n a, share_subsys]
  rw [RankTwoForms.SubsystemClass.hamming_eq p z n a] at w ⊢
  rw [le_div_iff₀' (over_subsystemClassMk.1 w).2.2.2.2, ψ.mul_share w dw.2 (dn _).2 (da ⟨fa, a⟩ _).2]
  refine le_trans (excess_mono₃ ?_ le_rfl) ((ψ.excess_value_le_excess dv.1 dk.1 dv.2 dk.2).trans_eq (Hulls.excess_inf_right_of_le₂ inf_le_left _))
  exact (le_inf (ψ.spec.mono dw (dn _) inf_le_left) ((ψ.spec.mono dw (Class.atLeast _ (dz _)) inf_le_right).trans move)).trans
    (le_value_words p d ⟨fb, o⟩ ⟨ψ.le kn, n⟩ inf_le_left _)

end SteinbergRankThree.Descent.Tower.Mass
