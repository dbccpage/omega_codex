import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.LinearSystems
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.CellPacking
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.BlockTuple

noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix FormsAsCovers.Tuples Lin.Sub
open Yoneda (inside range_le_iff le_img le_pre)

variable {B : Ground} {P ρ : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg H}
  {R : Inner Y H A} (F : R.Folding deg) {S T : Set Site}

variable (Y deg) in
def fresh (S : Set Site) : Subring (blocks Y deg) where
  carrier := {s | Lies Sᶜ s.1}
  zero_mem' := .of_fixed smul_zero
  one_mem' := .of_fixed fun g => Matrix.ext fun i j => by simp [one_apply]
  neg_mem' h := Lies.of h (by simp)
  add_mem' h k := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual)
  mul_mem' {s t} h k := (lies_prod.2 ⟨h, k⟩).of fun g e => .trans (Matrix.ext fun i j => by simp [mul_apply, Finset.smul_sum]) (congrArg (fun p => p.1 * p.2) e)

variable (deg) in
def scalar (c : UltraPower Y.K late) : blocks Y deg := ⟨diagonal fun _ _ => Y.const fun _ => c, fun i j _ => by rw [diagonal_apply]; split; exacts [‹i = j› ▸ const_mem_sub .., zero_mem _]⟩

theorem scalar_mem {c : UltraPower Y.K late} (o : Lies Sᶜ c) : scalar deg c ∈ fresh Y deg S := o.of fun g e => Matrix.ext fun i j => by
  simp only [scalar, Matrix.smul_apply, diagonal_apply]; split
  exacts [funext₂ fun _ _ => (OpHom.map_smul' ..).symm.trans (congrArg _ e), smul_zero _]

variable (R) in
def value : UltraPower Y.K late →+* Op A.L := (R.κ.comp R.j).toRingHom.comp ((moveHom R.site).comp (mk₃.comp ((Pi.constRingHom _ _).comp ((UltraPower.mk late).comp (Pi.constRingHom _ _)))))

theorem lies_value {c : UltraPower Y.K late} (o : Lies Sᶜ c) : Lies (B.rows ∪ R.site '' S)ᶜ (value R c) :=
  (R.κ.comp R.j).lies_iff.2 <| (lies_move R.site (o.of fun g e => (smul_mk₃ g _).trans (congrArg mk₃ (funext fun _ => ((UltraPower.diag late).map_smul' g c).symm.trans (congrArg _ e))))).mono <| by
    rintro _ ⟨t, n, rfl⟩ (m | m); exacts [R.range_site.le ⟨t, rfl⟩ m, n (R.site.injective.mem_set_image.1 m)]

theorem fold_eq (c : ℕ × ℕ × ℕ → _) {s : blocks Y deg} (h : s.1 = diagonal fun _ q => Y.const (c q)) : F.fold s = R.κ (R.j (QuaternionForms.move R.site (mk₃ (UltraPower.mk late <| c ·)))) := by
  have e : R.block deg s = R.κ (R.j (QuaternionForms.move R.site (mk₃ (UltraPower.mk late <| c ·)))) • R.block deg 1 := Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => by
    obtain rfl | n := eq_or_ne i j
    exacts [by simpa [block, h] using! congrFun₂ (R.const c (F.isConvex i)) a b, by simp [block, h, n, R.act_zero (F.isConvex j) (F.isConvex i)]]
  have k (p x) : Commute (F.U () p) (R.κ (R.j (QuaternionForms.move R.site x))) := Apart.commute ⟨_, ((lies_prod.1 F.lies).1.apply ()).apply p,
    (R.κ.comp R.j).lies_iff.2 ((lies_move _ (Nominal.lies x)).mono (Set.image_univ.trans R.range_site).le)⟩
  rw [← _root_.mul_one (R.κ _), ← F.fold.map_one, fold_apply, fold_apply, e]
  simp only [mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc, (k _ _).left_comm, Subring.coe_one]

theorem fold_const (c) : F.fold (scalar deg c) = value R c := F.fold_eq (fun _ _ => c) rfl

theorem const_mem {c} (o : Lies B.rowsᶜ (R.κ (R.j c))) : R.κ (R.j c) ∈ F.fold.range := by
  obtain ⟨c, -, rfl⟩ := Yoneda.exists_moved (((R.κ.comp R.j).lies_iff.1 o).mono (Set.image_univ.trans R.range_site).ge)
  obtain ⟨c, rfl⟩ := mk₃_surjective c
  choose x e using fun q => UltraPower.mk_surjective late (c q)
  exact ⟨⟨diagonal fun _ q => Y.const (x q), fun i j _ => by rw [diagonal_apply]; split; exacts [‹i = j› ▸ const_mem_sub .., zero_mem _]⟩, funext e ▸ F.fold_eq x rfl⟩

theorem rk_subdiagonal {K : Type} [OpField K] {n} {a : K} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (h : ∀ i j, j < i → M i j = if i.1 = j + 1 then a else 0) : n * ‖a‖ ≤ Mx.rk M :=
  le_trans (by simp [h]) ((Yoneda.rk_triangular (M.submatrix .succ .castSucc) fun i j l => (h _ _ (by simpa using l.le)).trans (by simp [Fin.val_inj, l.ne'])).trans (Mx.rk_submatrix_le ..))

theorem exists_sites (R : Inner Y H A) {α : Type} [MulAction 𝔖 α] [Nominal α] (x : α) : ∃ S : Set Site, S.Countable ∧ Lies (B.rows ∪ R.site '' S) x :=
  let ⟨_, c, o⟩ := exists_lies x; ⟨_, c.preimage R.site.injective, o.mono (by rw [Set.image_preimage_eq_inter_range, R.range_site]; exact fun t m => (em _).imp_right (⟨m, ·⟩))⟩

set_option maxHeartbeats 400000 in
theorem exists_max (c : S.Countable) (p q : Op A.L) : ∃ a ∈ fresh Y deg S, ∀ {n} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (fresh Y deg S)),
    Mx.rk (M.map (q * F.fold · * p)) ≤ (n + 1) * ‖q * F.fold a * p‖ := by
  classical
  obtain ⟨U, count, on⟩ := exists_sites R (p, q)
  have key {n T} (E : Fin (n + 1) → Fin (n + 1) → UltraPower Y.K late) (u : Hall.IsUnits E) (o : ∀ i j, Lies T (E i j)) (sub : U ⊆ Tᶜ) (M : Matrix _ _ (blocks Y deg))
      (m : ∀ i j, M i j ∈ fresh Y deg T) : Mx.rk (M.map (q * F.fold · * p)) = (n + 1) * ‖q * F.fold (∑ i, ∑ j, scalar deg (E i j) * M i j) * p‖ := by
    replace on := lies_prod.1 (on.mono (Set.union_subset_union_right _ (Set.image_mono sub)))
    have comm (i j) {x} (l : Lies (B.rows ∪ R.site '' Tᶜ) x) : Commute x (value R (E i j)) := Apart.commute ⟨_, l, lies_value (by simpa using o i j)⟩
    rw [rk_fold (u.map (value R)) (M.map (q * F.fold · * p)) fun a b i j => (comm a b ((lying _ _).mul_mem (mul_mem on.2 (F.lies_fold (m i j))) on.1)).symm]
    simp [fold_const, Finset.mul_sum, Finset.sum_mul, mul_assoc, (comm _ _ on.2).left_comm]
  have units {V : Set Site} (c : V.Countable) : ∃ (T : ℕ → Set Site) (E : ∀ n, Fin (n + 1) → Fin (n + 1) → UltraPower Y.K late), (Pairwise fun a b => T a ⊆ (T b)ᶜ) ∧
      ∀ n, Hall.IsUnits (E n) ∧ (∀ i j, Lies (T n) (E n i j)) ∧ V ⊆ (T n)ᶜ := by
    obtain ⟨⟨J, d⟩, ⟨e⟩⟩ := And.intro (Yoneda.exists_avoid c) (Cardinal.eq (α := ℕ × Site) (β := Site) |>.1 (by simp))
    choose E _ u _ using fun n => Hall.exists_units (Fin (n + 1)) (UltraPower Y.K late) c
    let K (n) := ((Function.Embedding.sectR n _).trans e.toEmbedding).trans J
    exact ⟨fun n => K n '' .univ, _, by rintro a b n _ ⟨s, -, rfl⟩ ⟨t, -, e⟩; simp [K, n.symm] at e,
      fun n => ⟨(u n).map (moveHom (K n)), fun _ _ => lies_move _ (Nominal.lies _), fun t m ⟨_, _, e⟩ => d.notMem_of_mem_right m ⟨_, e⟩⟩⟩
  let f (s : fresh Y deg S) := ‖q * F.fold s * p‖
  have bdd : BddAbove (.range f) := ⟨1, Set.forall_mem_range.2 fun _ => Laurent.rank_le_one _⟩
  have : Nonempty (fresh Y deg S) := ⟨⟨0, zero_mem _⟩⟩
  choose s large using fun n : ℕ => exists_lt_of_lt_ciSup (f := f) (sub_lt_self _ (Nat.one_div_pos_of_nat (n := n)))
  obtain ⟨V, few, lies⟩ := exists_lies fun n i j => (s n).1.1 i j
  obtain ⟨T, E, apart, h⟩ := units (count.union (c.union few))
  simp only [Set.union_subset_iff] at h
  let t (n) : blocks Y deg := ⟨.of fun i j k => if n ≤ k.1 then (s n).1.1 i j k else 0, fun i j k => by rw [of_apply]; split; exacts [(s n).1.2 i j k, zero_mem _]⟩
  have mem {Z n} (o : (s n).1 ∈ fresh Y deg Z) : t n ∈ fresh Y deg Z := Lies.of o fun g e => Matrix.ext fun i j => funext fun k =>
    (smul_ite_zero (n ≤ k.1) g ((s n).1.1 i j k)).trans (congrArg (ite (n ≤ k.1) · 0) (congrFun₃ e i j k))
  have same (n) : F.fold (t n) = F.fold (s n) := sub_eq_zero.1 <| by
    rw [← map_sub, fold_apply, show R.block deg ↑(t n - s n) = 0 from Matrix.ext fun a b => congrFun₂ (R.null ⟨F.isConvex _, F.isConvex _, (t n - s n).2 a.1 b.1⟩ <|
      Yoneda.null_iff.2 fun ε p => ((tendsto_stage.mono_right Nat.hyperfilter_le_atTop).eventually_ge_atTop n).mono fun k l => by simpa [t, l] using p.le) a.2 b.2]; simp
  let M (n) : Matrix (Fin (n + 1)) (Fin (n + 1)) (blocks Y deg) := .of fun i j => if i.1 = j + 1 then t n else 0
  have low {Z n} (o : (s n).1 ∈ fresh Y deg Z) (i j) : M n i j ∈ fresh Y deg Z := by simp only [M, of_apply]; split; exacts [mem o, zero_mem _]
  let w (n) := ∑ i, ∑ j, scalar deg (E n i j) * M n i j
  let sum (N : ℕ → Finset ℕ) : blocks Y deg := ⟨.of fun i j k => ∑ n ∈ N k.1, (w n).1 i j k, fun i j k => sum_mem fun n _ => (w n).2 i j k⟩
  have off {Z N} (o : ∀ k, ∀ n ∈ N k, (s n).1 ∈ fresh Y deg Z ∧ T n ⊆ Zᶜ) : sum N ∈ fresh Y deg Z := lies_pi.2 fun i => lies_pi.2 fun j => lies_pi.2 fun k =>
    Finset.sum_induction _ (Lies Zᶜ) (fun _ _ a b => (lies_prod.2 ⟨a, b⟩).of (by simp +contextual)) (.of_fixed smul_zero) fun n m =>
      ((Lies.apply (show w n ∈ fresh Y deg Z from sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (scalar_mem (((h n).2.1 _ _).mono (o _ n m).2)) (low (o _ n m).1 _ _)) i).apply j).apply k
  have split (n) : sum .Iic = w n + sum (Finset.Iic · |>.erase n) := Subtype.ext <| Matrix.ext fun i j => funext fun k => by
    by_cases l : n ≤ k.1
    · exact (Finset.add_sum_erase _ (fun n => (w n).1 i j k) (Finset.mem_Iic.2 l)).symm
    have z (a b i) : (M n a b).1 i j k = 0 := by simp only [M, of_apply]; split <;> simp [t, l]
    simp [sum, l, w, Matrix.sum_apply, mul_apply, z]
  have top : ⨆ s, f s ≤ ‖q * F.fold (sum .Iic) * p‖ := by
    refine le_of_tendsto' (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).const_sub (⨆ s, f s)) fun n : ℕ => (?_ : _ - 2 * (n + 1 : ℝ)⁻¹ ≤ _)
    have far (m) : (s m).1 ∈ fresh Y deg (T n) := (lies.apply m).mono (h n).2.2.2.2
    have rest := off (Z := T n) (N := (Finset.Iic · |>.erase n)) fun _ m k => ⟨far m, apart (Finset.ne_of_mem_erase k)⟩
    rw [split n]; generalize sum (Finset.Iic · |>.erase n) = r at rest
    specialize key (E n) (h n).1 (h n).2.1 (h n).2.2.1 (M n + diagonal fun _ => r) fun i j => add_mem (low (far n) i j) (by rw [diagonal_apply]; split; exacts [rest, zero_mem _])
    have one : F.fold (∑ i, scalar deg (E n i i)) = 1 := by rw [map_sum, ← (value R).map_one, ← (h n).1.sum, map_sum]; simp only [fold_const]
    conv_rhs at key => simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul]
    rw [F.fold.map_add, F.fold.map_mul, one, one_mul, ← F.fold.map_add] at key
    replace key := (rk_subdiagonal (a := q * F.fold (s n) * p) _ fun i j l => by
      rw [map_apply, Matrix.add_apply, diagonal_apply_ne _ l.ne', add_zero]; simp only [M, of_apply]; split; exacts [by rw [same], by rw [F.fold.map_zero, mul_zero, zero_mul]]).trans key.le
    have := Laurent.rank_le_one (q * F.fold (s n) * p)
    specialize large n
    simp only [f, w] at large ⊢; field_simp at large ⊢; linarith
  refine ⟨_, off (N := .Iic) fun _ n _ => ⟨(s n).2, Set.subset_compl_comm.1 (h n).2.2.2.1⟩, fun {n} M => ?_⟩
  obtain ⟨V, few, lies⟩ := exists_lies fun a b i j => (M a b).1.1 i j
  obtain ⟨T, E, -, h⟩ := units (count.union (c.union few))
  simp only [Set.union_subset_iff] at h
  exact (key (E n) (h n).1 (h n).2.1 (h n).2.2.1 (M.map (↑)) fun i j => ((lies.apply i).apply j).mono (h n).2.2.2.2).trans_le (mul_le_mul_of_nonneg_left ((le_ciSup bdd
    ⟨_, sum_mem fun i _ => sum_mem fun j _ => mul_mem (scalar_mem (((h n).2.1 i j).mono (Set.subset_compl_comm.1 (h n).2.2.2.1))) (M i j).2⟩).trans top) (by positivity))

theorem exists_trim (c : S.Countable) (Z : A.L.Sub Unit) : ∃ a ∈ fresh Y deg S, ∀ b ∈ fresh Y deg S, img (F.fold b) (Z ⊓ pre (F.fold a) Z) ≤ Z ⊔ img (F.fold a) Z := by
  obtain ⟨p, -, rfl⟩ := exists_idem Z
  obtain ⟨q, h⟩ := exists_equation p
  obtain ⟨a, m, max⟩ := F.exists_max c p q
  refine ⟨a, m, fun b k => ?_⟩
  obtain ⟨x, -, e⟩ := exists_idem (p.range ⊓ pre (F.fold a) p.range)
  obtain ⟨x, rfl⟩ := range_le_iff.1 (e.trans_le inf_le_left)
  obtain ⟨t, z⟩ := Yoneda.dvd_of_rk (a := q * F.fold a * p) (b := q * F.fold b * p) (x := x) (by
    convert max (n := 1) !![⟨a, m⟩, ⟨b, k⟩; 0, ⟨a, m⟩] using 2
    exacts [by ext1 i j; fin_cases i <;> fin_cases j <;> simp, by norm_num]) (by simpa only [mul_assoc] using (h _).1 (range_le_iff.1 (le_pre.1 (e.trans_le inf_le_right))))
  rw [← e, img_range, ← sub_add_cancel (F.fold b * _) (F.fold a * (p * t))]
  exact (Yoneda.inside_sup ..).ge (Submodule.add_mem_sup (range_le_iff.2 ((h _).2 (by simpa only [mul_sub, sub_eq_zero, mul_assoc] using z))) (le_img.2 ⟨_, range_le_iff.2 ⟨t, rfl⟩, rfl⟩))

end FormsAsCovers.Summit.Prime.Inner.Folding
