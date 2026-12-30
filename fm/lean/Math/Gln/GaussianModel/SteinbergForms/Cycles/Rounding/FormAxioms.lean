import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.Defs
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.Koszul

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Round Move Cx Filter Finset CategoryTheory
open GaussianFoundations.Laurent (Op Lies)

variable {K : Lin} [Tensor K] {σ : Type} {m n : ℕ}

theorem Round.difference_monomial (M : Multiset σ) (l : List (σ → ℝ)) (e : l.length = M.card + 1) : difference (fun u => (M.map u).prod) l = 0 := by
  have lin (f g : (σ → ℝ) → ℝ) (c w l) : difference (fun u => f u + c * g (u + w)) l = fun u => difference f l u + c * difference g l (u + w) := by
    unfold difference; induction l with
    | nil => rfl
    | cons a l i => ext u; simp only [List.foldr, i, add_right_comm u a]; ring
  have snoc (f : (σ → ℝ) → ℝ) (l w) : difference f (l ++ [w]) = difference (fun u => f (u + w) - f u) l := by simp [difference]
  have mul (s : σ) (n f) (h : ∀ l : List _, l.length = n → difference f l = 0) (l : List _) (e : l.length = n + 1) : difference (fun u => u s * f u) l = 0 := by
    induction n generalizing f l with
    | zero => obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 e; obtain rfl : f = 0 := h [] rfl; ext; simp [difference]
    | succ n i =>
      obtain rfl | ⟨l, w, rfl⟩ := l.eq_nil_or_concat'; cases e
      simp at e
      have := lin (fun u => u s * (f (u + w) - f u)) f (w s) w l
      rw [i _ (fun l e => by rw [← snoc, h _ (by simpa)]) l e, h l e] at this
      rw [snoc]; exact (congrArg (difference · l) (by ext; simp; ring)).trans (this.trans (by ext; simp))
  induction M using Multiset.induction generalizing l with
  | empty => obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 e; ext; simp [difference]
  | cons s M i => simpa using mul s _ _ i l (by simpa using e)

theorem Round.exists_units {I : Type} [Fintype I] [DecidableEq I] {Φ : K.Sub (I ⊕ Unit)} (p : IsPacking Φ) {P : Class K} (c : P Φ) :
    ∃ u : I → I → Op K, (∀ i j, P (u i j).graph) ∧ (∀ i j k l, u i j * u k l = if j = k then u i l else 0) ∧ ∑ i, u i i = 1 := by
  obtain ⟨Q, s⟩ := p.source
  have onto (x) : ∃ v, Φ.Rel v x := mem_map_snd.1 (p.target.ge trivial)
  have fn {x} (h : Φ.Rel 0 x) : x = 0 := funext fun i => congrFun (Lin.Sub.mem_bot.1 (p.functional.le ⟨h, by simp⟩)) (.inr i)
  have inj {v} (h : Φ.Rel v 0) : v = 0 := funext fun i => congrFun (Lin.Sub.mem_bot.1 (p.injective.le ⟨h, by simp⟩)) (.inl i)
  have eq {v x y} (h : Φ.Rel v fun _ => x) (k : Φ.Rel v fun _ => y) : x = y := sub_eq_zero.1 (congrFun (fn (sub_self v ▸ h.sub k)) ())
  have ex (i j : I) : ∃ u : Op K, P u.graph ∧ ∀ {v x}, (Φ.Rel v fun _ => x) → Φ.Rel (Pi.single i (v j)) fun _ => u x := by
    obtain ⟨m, e⟩ : ∃ m : GaussianFoundations.Mat I I, ∀ v : I → K.M, m.app v = Pi.single i (v j) := ⟨.of fun v l => if l = i then v j else 0, fun v => by ext; simp [Pi.single_apply]⟩
    obtain ⟨Γ, c, r⟩ : ∃ Γ : K.Sub (Unit ⊕ Unit), P Γ ∧ ∀ {x y}, Γ.Rel x y ↔ ∃ v, Φ.Rel v x ∧ Φ.Rel (Pi.single i (v j)) y :=
      ⟨(Φ.comap (.pair .snd (Mat.fst.comp .fst)) ⊓ Φ.comap (.pair (m.comp .snd) (Mat.snd.comp .fst))).map .fst, by in_class, by
        intro x y; rw [Lin.Sub.Rel, mem_map_fst]; simp [Lin.Sub.Rel, e]⟩
    obtain ⟨u, rfl⟩ := (Op.exists_graph (Γ := Γ)).2 ⟨top_unique fun x _ => by
      obtain ⟨v, h⟩ := onto x
      obtain ⟨y, k⟩ := mem_map_fst.1 (s.ge (x := Pi.single i (v j)) (Lin.Sub.mem_pow.2 fun l => by
        have := Lin.Sub.mem_pow.1 (s.le (mem_map_fst.2 ⟨_, h⟩)) j; by_cases l = i <;> simp [*]))
      exact mem_map_fst.2 ⟨y, r.2 ⟨v, h, k⟩⟩, bot_unique fun y h => by
      obtain ⟨v, a, b⟩ := (@r 0 y).1 (by simpa [Lin.Sub.Rel] using h)
      exact fn (by simpa [inj a] using b)⟩
    refine ⟨u, c, fun {v x} h => ?_⟩
    obtain ⟨w, a, b⟩ := (@r (fun _ => x) fun _ => u x).1 (by simp)
    rwa [sub_eq_zero.1 (inj (v := v - w) (by simpa using h.sub a))]
  choose u c h using ex
  refine ⟨u, c, fun i j k l => ?_, ?_⟩ <;> ext x <;> obtain ⟨v, r⟩ := onto fun _ => x
  · refine eq (h i j (h k l r)) ?_; by_cases j = k <;> simp [*, h i l r, ← Pi.zero_def]
  · refine eq ?_ r
    exact (congrArg (· ∈ Φ) (by ext (i | i) <;> simp)).mp (sum_mem (t := univ) fun i _ => h i i r)

namespace Forms
variable [Fintype σ] (𝒜 : Forms K σ m)

theorem exists_apart (w) {U : Set Site} (c : U.Countable) : ∃ L, 𝒜.IsLine L ∧ 𝒜.width L = w ∧ Disjoint U (𝒜.sites L) :=
  have ⟨L, a, b⟩ := 𝒜.exists_line w
  have ⟨g, d⟩ := Site.exists_disjoint (𝒜.countable L) c
  ⟨g • L, 𝒜.isLine_smul g a, by rwa [𝒜.width_smul], by rwa [𝒜.sites_smul]⟩

theorem rich_placed_forms : 𝒜.placed.Rich where
  units I _ _ _ := have ⟨_, p, c⟩ := 𝒜.rich.packings I
    (exists_units p c).imp fun _ h => h.imp_left fun h i j => 𝒜.const_mem 𝒜.isLine_one (h i j) (by simp [𝒜.sites_one])
  sum w V h := (𝒜.exists_limit w V fun n => sum_mem (t := range n) fun i _ => h i).imp fun _ l => l.imp_right fun l k o =>
    Op.lies_iff.2 <| l k <| (eventually_gt_atTop k).mono fun n u => Op.lies_iff.1 <| by
      rw [← sum_erase_eq_sub (mem_range.2 u)]
      exact sum_induction _ _ (fun _ _ a b => (Laurent.lies_prod.2 ⟨a, b⟩).of (by simp +contextual)) (.of_fixed smul_zero) fun i m => o i (ne_of_mem_erase m)
  factor {L f t} h o p l := by
    obtain ⟨E, a, b⟩ := 𝒜.exists_line fun _ => t
    obtain ⟨M, c, d, e⟩ := 𝒜.exists_apart (fun s => 𝒜.width L s - t) (𝒜.countable E)
    have line := 𝒜.isLine_mul.2 ⟨a, c, e⟩
    obtain ⟨u, x, v, y, i, -⟩ := 𝒜.placed.exists_iso o (𝒜.one_mem_iff.2 line) (by ext; simp [𝒜.width_mul, b, d])
    obtain ⟨n, r, z, k, s⟩ := 𝒜.exists_factor line (by simp [b, p]) (d ▸ fun s => sub_nonneg.2 (l s)) (𝒜.comp_mem x h)
    refine ⟨E, 𝒜.one_mem_iff.2 a, b, n, (v * r ·), z, fun j => ⟨𝒜.comp_mem y ?_, (k j).2.2⟩, by simp only [mul_assoc]; rw [← mul_sum, ← s, ← mul_assoc, i, one_mul]⟩
    simpa [mul_comm] using (𝒜.twist_mem (by simpa) (mul_comm E M ▸ line) (k j).2.1).2 (k j).1

theorem len_line {L} (h : 1 ∈ 𝒜.Hom L L) : 𝒜.len (fun _ => L) (1 : Matrix Unit Unit _) = vol m (𝒜.width L) := by
  have e : image (1 : Matrix Unit Unit (Op K)) = ⊤ := top_unique fun x _ => by
    rw [image, univ_unique, sup_singleton, mem_map_snd]
    exact ⟨x, Lin.Sub.mem_inter.2 fun _ => by rw [Lin.Sub.mem_comap]; convert (Op.rel_graph (x := 1) (v := x) (w := x)).2 rfl using 0; unfold Lin.Sub.Rel; congr!; ext (i | i) <;> simp⟩
  have k : 𝒜.IsMap (fun _ => L) (fun _ => L) (1 : Matrix Unit Unit _) := fun _ _ => h
  simpa [e] using (𝒜.len_le k fun _ => le_rfl).antisymm (𝒜.le_len k fun _ => le_rfl)

theorem len_one_le (F : Cx 𝒜.bundles) : 𝒜.length.len F.line (1 : Matrix F.ι F.ι _) ≤ ∑ i, vol m (𝒜.width (F.line i)) := by
  have a i : Matrix.submatrix 1 id (fun _ => i) ∈ maps (free ⟨_, F.one_mem i⟩ Unit (F.deg i)) F 0 := fun j _ => F.one_maps j i
  have b i : Matrix.submatrix 1 (fun _ => i) id ∈ maps F (free ⟨_, F.one_mem i⟩ Unit (F.deg i)) 0 := fun _ => F.one_maps i
  refine le_trans (le_of_eq ?_) ((le_sum_of_subadditive_on_pred (𝒜.length.len F.line) (· ∈ maps F F 0) (𝒜.length.len_zero F F).le (fun _ _ => 𝒜.length.len_add)
    (fun _ _ => add_mem) _ fun i _ => mul_maps (a i) (mul_maps (one_maps _) (b i) rfl)).trans
      (sum_le_sum fun i _ => (𝒜.length.len_le (a i) (one_maps _) (b i) rfl).trans (𝒜.len_line (F.one_mem i)).le))
  congr 1; ext1; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

theorem length_full [NeZero m] : 𝒜.length.Full := fun F G f h ε z => by
  by_cases d : ∀ i, F.deg i = 0
  swap; exact ⟨𝒜.bundles.O 0, 0, (width_O 0).ge, 0, zero_mem _, by simp, by simp [d]⟩
  obtain ⟨n, E, g, line, k, e, l⟩ := 𝒜.exists_kernel (fun j => 𝒜.one_mem_iff.1 (F.one_mem j)) (isMap h) ε z
  let L : {L // 1 ∈ 𝒜.bundles.Hom L L} := ⟨E, 𝒜.one_mem_iff.2 line⟩
  replace k : g ∈ maps (free L (Fin n) 0) F 0 := fun i j => ⟨k i j, fun _ => d i⟩
  replace l := (𝒜.len_one_le F).trans l
  by_cases nef : 0 ≤ 𝒜.width E
  · exact ⟨L, n, nef, g, k, e, fun _ => l⟩
  obtain ⟨s, u⟩ := not_forall.1 nef
  refine ⟨𝒜.bundles.O 0, 0, (width_O 0).ge, 0, zero_mem _, by simp, fun _ => l.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)⟩
  refine ((𝒜.length.len_le k (one_maps _) (one_maps _) (by simp)).trans (𝒜.len_one_le _)).trans_eq
    ((sum_eq_zero fun _ _ => prod_eq_zero (mem_univ s) ?_).trans (𝒜.length.len_zero (free (𝒜.bundles.O 0) (Fin 0) 0) F).symm)
  simpa [NeZero.ne m] using (not_le.1 u).le

theorem length_regular : Placed.Regular (𝒮 := 𝒜.placed) 𝒜.length (vol m) (m * Fintype.card σ + 1) where
  volume h _ := 𝒜.len_line h
  degree l e nef u p := by
    refine Eq.trans ?_ (congrFun (difference_monomial (m • univ.val) l (by simpa using e)) u)
    clear e; induction l generalizing u with
    | nil => simpa [difference, vol, Multiset.map_nsmul, Multiset.prod_nsmul, ← prod_pow] using prod_congr rfl fun s _ => congrArg (· ^ m) (max_eq_left (p s))
    | cons w l i => rw [List.forall_mem_cons] at nef; exact congrArg₂ (· - ·) (i nef.2 _ (add_nonneg p nef.1)) (i nef.2 u p)
  out {k} w nef := by
    obtain ⟨L, line, width⟩ : ∃ L : Fin k → 𝒜.Line, 𝒜.IsLine (∏ i, L i) ∧ ∀ i, 𝒜.width (L i) = w i := by
      clear nef; induction k with
      | zero => exact ⟨1, by simp [𝒜.isLine_one]⟩
      | succ k i =>
        obtain ⟨L, a, b⟩ := i (Fin.tail w)
        obtain ⟨E, c, d, e⟩ := 𝒜.exists_apart (w 0) (𝒜.countable (∏ i, L i))
        exact ⟨Fin.cons E L, by simp [𝒜.isLine_mul, a, c, e.symm], Fin.cases d b⟩
    obtain ⟨U, x, h, d, e⟩ := 𝒜.exists_regular L line fun i => width i ▸ nef i
    choose count sites o mem unit using h
    refine ⟨L, U, x, fun i => ⟨𝒜.one_mem_iff.2 (𝒜.width_le (mem i) (unit i).ne_zero).2.1, width i, sites i, supports_iff.2 ⟨count i, o i⟩, mem i⟩, d, fun E a b c => ?_⟩
    rw [𝒜.one_mem_iff] at a
    have e := e univ E a b fun i _ => c i
    simp only [width, powerset_univ, ← compl_eq_univ_sdiff] at e
    refine (sub_le_sub_left ?_ _).trans e.le
    have off {X} (s : Finset (Fin k)) (h : ∀ j ∈ s, Disjoint X (U j)) : Disjoint X (𝒜.sites (∏ j ∈ s, L j)) :=
      prod_induction _ (Disjoint X <| 𝒜.sites ·) (by simp +contextual [𝒜.sites_mul]) (by simp [𝒜.sites_one]) fun j m => (h j m).mono_right (sites j)
    have all := 𝒜.isLine_mul.2 ⟨a, line, off _ fun j _ => (c j).symm⟩
    have split i : L i * (E * ∏ j ∈ univ.erase i, L j) = E * ∏ j, L j := by rw [mul_left_comm, mul_prod_erase _ _ (mem_univ i)]
    have rest i := (𝒜.isLine_mul.1 (split i ▸ all)).2.1
    refine le_trans (le_of_eq ?_) (𝒜.len_right (L := fun i : (univ : Finset (Fin k)) => E * ∏ j ∈ univ.erase i.1, L j) (L'' := fun _ => E * ∏ j, L j)
      (f := .of fun i j => if i = j.1 then 1 else 0) (fun i j => by dsimp; split <;> simp [𝒜.one_mem_iff, *]) fun _ i => ?_)
    · congr 1; ext1; simp [Matrix.mul_apply]
    rw [← split i]
    simpa only [one_mul, Matrix.of_apply] using (𝒜.twist_mem (by simpa using rest i) ((split i).symm ▸ all) (On.compl (o i) (by
      rw [𝒜.sites_mul, Set.disjoint_union_left]; exact ⟨(c i).symm, (off _ fun j m => d (ne_of_mem_erase m).symm).symm⟩))).2 (mem i)

instance : 𝒜.bundles.Perfect := 𝒜.rich_placed_forms.perfect

theorem base [NeZero m] : 𝒜.length.theory.Base (m * Fintype.card σ + 1) := 𝒜.length_regular.base 𝒜.rich_placed_forms 𝒜.length_full

end Forms
end SteinbergForms
