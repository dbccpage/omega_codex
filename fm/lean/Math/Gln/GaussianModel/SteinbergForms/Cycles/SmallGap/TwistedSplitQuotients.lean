import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.LineBundleSections

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable {x y : Op K} {w w' : ℝ} {X : α → K.Sub Unit} {Y : β → K.Sub Unit} {N Q : K.Sub Unit}

theorem exists_disjoint {α : Type} [Finite α] {p : α → Set Site → Prop} (h : ∀ a R, R.Countable → ∃ A, A.Countable ∧ Disjoint A R ∧ p a A) {R : Set Site}
    (r : R.Countable) : ∃ A : α → Set Site, (∀ a, (A a).Countable ∧ Disjoint (A a) R ∧ p a (A a)) ∧ Pairwise fun a b => Disjoint (A a) (A b) := by
  induction α using Finite.induction_empty_option with
  | of_equiv e i => exact have ⟨A, k, d⟩ := i (h <| e ·); ⟨A ∘ e.symm, fun a => by simpa using k (e.symm a), d.comp_of_injective e.symm.injective⟩
  | h_empty => exact ⟨nofun, nofun, nofun⟩
  | h_option i =>
    obtain ⟨A, k, d⟩ := i (h <| some ·); obtain ⟨B, c, o, q⟩ := h none _ (r.union (Set.countable_iUnion (k · |>.1)))
    rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at o
    exact ⟨Option.elim' B A, Option.rec ⟨c, o.1, q⟩ k, by rintro (_ | a) (_ | b) n; exacts [(n rfl).elim, o.2 b, (o.2 a).symm, d (by simpa using n)]⟩

theorem exists_perm_off {γ : Type} [Countable γ] (u : U.Countable) (a : A.Countable) (d : Disjoint U A) (x : γ → Op K) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ U, g s = s) ∧ ∀ i, On Aᶜ (g • x i).graph := by
  obtain ⟨V, c, o⟩ := exists_on_family (x · |>.graph); obtain ⟨g, f, k⟩ := exists_perm_disjoint u c a d.symm
  exact ⟨g, f, fun i => by rw [Op.graph_smul]; exact On.mono (On.image (o i) g) k.subset_compl_left⟩

theorem smul_eq {g : Equiv.Perm Site} (o : On U x.graph) (f : ∀ s ∈ U, g s = s) : g • x = x := Op.graph_inj.1 (by rw [Op.graph_smul, On.fixed o f])

theorem smul_mem {g : Equiv.Perm Site} (m : x ∈ 𝒜.Hom E E') (f : ∀ s ∈ U, g s = s) (a : 𝒜.sites E ⊆ U) (b : 𝒜.sites E' ⊆ U) : g • x ∈ 𝒜.Hom E E' := by
  simpa only [𝒜.smul_eq (f · <| a ·), 𝒜.smul_eq (f · <| b ·)] using 𝒜.smul_mem g m

theorem exists_iso (h : 𝒜.IsLine E) (k : 𝒜.IsLine E') (e : 𝒜.width E = 𝒜.width E') (u : U.Countable) (d : Disjoint U (𝒜.sites E ∪ 𝒜.sites E')) :
    ∃ x ∈ 𝒜.Hom E E', ∃ y ∈ 𝒜.Hom E' E, y * x = 1 ∧ On Uᶜ x.graph ∧ On Uᶜ y.graph := by
  obtain ⟨x, a, n⟩ := 𝒜.exists_unit h k e.le; obtain ⟨y, b, r⟩ := 𝒜.regular a e
  obtain ⟨g, f, o⟩ := exists_perm_off ((𝒜.countable E).union (𝒜.countable E')) u d.symm (cond · x y)
  exact ⟨_, smul_mem a f (by simp) (by simp), _, smul_mem b f (by simp) (by simp),
    by rw [← smul_mul', n.mul_left_cancel (show x * (y * x) = x * 1 by rw [← mul_assoc, r, mul_one]), smul_one], o true, o false⟩

theorem isLine_of_mem (m : x ∈ 𝒜.Hom E E') (n : x ≠ 0) : 𝒜.IsLine E ∧ 𝒜.IsLine E' := (𝒜.width_le m n).imp_right And.left

theorem twist_mem {L} (m : x ∈ 𝒜.Hom E E') (l : 𝒜.IsLine L) (d : Disjoint (𝒜.sites E ∪ 𝒜.sites E') (𝒜.sites L)) (o : On (𝒜.sites L)ᶜ x.graph) :
    x ∈ 𝒜.Hom (E * L) (E' * L) := by
  obtain rfl | n := eq_or_ne x 0; exact zero_mem _
  rw [Set.disjoint_union_left] at d
  exact (𝒜.twist_mem (𝒜.isLine_mul.2 ⟨(isLine_of_mem m n).1, l, d.1⟩) (𝒜.isLine_mul.2 ⟨(isLine_of_mem m n).2, l, d.2⟩) o).2 m

theorem range_mul_le {N : Lin} [Tensor N] {x y : Op N} {Q} (o : On U Q) (i : On Uᶜ x.graph) (l : y.range ≤ Q) : (x * y).range ≤ Q := fun v m => by
  obtain ⟨a, e⟩ := Op.mem_range.1 m
  convert Twigs.apply_mem (On.indep_compl o i) (l (Op.mem_range.2 ⟨a, rfl⟩) : (fun _ => y a) ∈ Q); exact e.symm

theorem range_sum_le {γ : Type} {s : Finset γ} {x : γ → Op K} (h : ∀ i, (x i).range ≤ Q) : (∑ i ∈ s, x i).range ≤ Q :=
  Finset.sum_induction _ (Op.range · ≤ Q) (fun _ _ a b => Op.range_add_le.trans (sup_le a b)) (by simp) fun i _ => h i

structure Splits (𝒜 : FormsOn K ι F) (N : K.Sub Unit) (X : α → K.Sub Unit) (U : Set Site) (w : ℝ) : Prop where
  countable : U.Countable
  on : ∀ i, On U (X i)
  sup : Finset.univ.sup X = N
  out : ∀ {L y}, (∀ s, w ≤ 𝒜.width L s) → Disjoint U (𝒜.sites L) → y ∈ 𝒜.Hom 1 L → On Uᶜ y.graph →
    ∃ p : α → Op K, (∀ i, p i ∈ 𝒜.Hom 1 L ∧ (p i).range ≤ X i) ∧ N ≤ (y - ∑ i, p i).ker

namespace Splits
variable (h : Splits 𝒜 N X U w)
include h

theorem on_sup : On U N := h.sup ▸ Class.finsetSup _ fun i _ => h.on i
theorem le (i) : X i ≤ N := h.sup ▸ Finset.le_sup (Finset.mem_univ i)

theorem mono (c : V.Countable) (s : U ⊆ V) (l : w ≤ w') : Splits 𝒜 N X V w' :=
  ⟨c, fun i => On.mono (h.on i) s, h.sup, fun a b m o => h.out (l.trans <| a ·) (b.mono_left s) m (On.mono o (Set.compl_subset_compl.2 s))⟩

theorem coarse : Splits 𝒜 N (fun _ : Unit => N) U w := ⟨h.countable, fun _ => h.on_sup, by simp, fun a b m o =>
  have ⟨p, i, k⟩ := h.out a b m o; ⟨fun _ => ∑ i, p i, fun _ => ⟨sum_mem fun j _ => (i j).1, range_sum_le fun j => (i j).2.trans (h.le j)⟩, by simpa using k⟩⟩

theorem off (a : ∀ s, w ≤ 𝒜.width E s) (m : y ∈ 𝒜.Hom 1 E) (c : A.Countable) (d : Disjoint U A) (e : Disjoint (U ∪ A) (𝒜.sites E)) (o : On (U ∪ A)ᶜ y.graph) :
    ∃ p : α → Op K, (∀ i, p i ∈ 𝒜.Hom 1 E ∧ (p i).range ≤ X i ∧ On Aᶜ (p i).graph) ∧ N ≤ (y - ∑ i, p i).ker := by
  obtain ⟨p, i, k⟩ := h.out a (by sites) m (by sites); obtain ⟨V, l, v, o⟩ := On.exists_countable o
  obtain ⟨g, f, z⟩ := exists_perm_off (h.countable.union (v.union (𝒜.countable E))) c (by sites) p
  refine ⟨(g • p ·), fun j => ⟨smul_mem (i j).1 f (by simp [𝒜.sites_one]) (by sites), ?_, z j⟩, ?_⟩
  · rw [Op.range_smul, ← On.fixed (On.inl (h.on j)) f]; exact (perm g : Emb K K).mono (i j).2
  · rw [← Finset.smul_sum, ← smul_eq (On.inr (On.inl o)) f, ← smul_sub, Op.ker_smul, ← On.fixed (On.inl h.on_sup) f]; exact (perm g : Emb K K).mono k

theorem mul (k : Splits 𝒜 Q Y V w') (d : Disjoint U V) (p : 0 ≤ w) (p' : 0 < w') : Splits 𝒜 (N ⊔ Q) (Sum.elim X Y) (U ∪ V) (w + w') := by
  have c := h.countable.union k.countable
  refine ⟨c, Sum.forall.2 ⟨(On.inl <| h.on ·), (On.inr <| k.on ·)⟩, by rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum, ← h.sup, ← k.sup]; rfl, fun {L y} a b m o => ?_⟩
  obtain rfl | n := eq_or_ne y 0; exact ⟨0, by simp, fun _ _ => by simp⟩
  obtain ⟨E, l, e, i⟩ := 𝒜.exists_apart (fun _ => w) c; obtain ⟨E', l', e', i'⟩ := 𝒜.exists_apart (𝒜.width L - fun _ => w) (c.union (𝒜.countable E))
  have line := 𝒜.isLine_mul.2 ⟨l', l, by sites⟩
  obtain ⟨u, mu, v, mv, inv, ou, ov⟩ := exists_iso (isLine_of_mem m n).2 line (by simp [𝒜.width_mul, e, e']) c (by rw [𝒜.sites_mul]; sites)
  obtain ⟨r, x, z, mem, sum⟩ := 𝒜.exists_factor line (fun s => by rw [e']; dsimp; linarith [a s]) (e ▸ fun _ => p) (𝒜.comp_mem mu m)
  obtain ⟨W, sub, cW, oW⟩ := On.exists_countable (op_mul ou o)
  obtain ⟨g, f, off⟩ := exists_perm_off (cW.union ((𝒜.countable E).union (𝒜.countable E'))) c (by sites) (Sum.elim x z)
  have ox (j) : On (U ∪ V)ᶜ (g • x j).graph := off (.inl j)
  have oz (j) : On (U ∪ V)ᶜ (g • z j).graph := off (.inr j)
  have ox' (j) : On (𝒜.sites E')ᶜ (g • x j).graph := by
    rw [Op.graph_smul, ← Site.image_of_fix (g := g) fun s (m : s ∈ 𝒜.sites E') => f s (.inr (.inr m)), ← Set.image_compl_eq g.bijective]; exact On.image (mem j).2.1 g
  have mx (j) := smul_mem (mem j).1 f (by simp [𝒜.sites_one]) (by sites)
  have mz (j) := smul_mem (mem j).2.2 f (by simp [𝒜.sites_one]) (by sites)
  choose s hs ks using fun j => h.off (by simp [e]) (mx j) (𝒜.countable E') (by sites) (by sites) (by sites [ox j, ox' j])
  choose t ht kt using fun j => k.off (E := E') (fun s => by rw [e']; dsimp; linarith [a s]) (mz j) h.countable d.symm
    (by sites) (by sites [oz j])
  refine ⟨Sum.elim (fun i => v * ∑ j, s j i * (g • z j - ∑ i, t j i)) fun i => v * ∑ j, g • x j * t j i, Sum.forall.2 ?_, ?_⟩
  swap
  · have : y = v * ∑ j, g • x j * g • z j := by simp only [← smul_mul', ← Finset.smul_sum, ← sum, smul_eq (On.inl oW) f, ← mul_assoc, inv, one_mul]
    rw [show y - _ = v * ∑ j, (g • x j - ∑ i, s j i) * (g • z j - ∑ i, t j i) by
      simp only [this, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, ← mul_add, ← mul_sub]; congr 1
      rw [Finset.sum_comm (γ := α), Finset.sum_comm (γ := β), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, ← Finset.mul_sum]; generalize g • x j = A; generalize g • z j = B; noncomm_ring]
    suffices ∀ j, N ⊔ Q ≤ ((g • x j - ∑ i, s j i) * (g • z j - ∑ i, t j i)).ker from fun q m =>
      Op.mem_ker.2 (by rw [Op.mul_apply, Op.sum_apply, Finset.sum_eq_zero fun j _ => Op.mem_ker.1 (this j m), map_zero])
    exact fun j => sup_le (fun q m => Op.mem_ker.2 (Op.mem_ker.1 (ks j (Twigs.apply_mem (v := q ()) (On.indep_compl h.on_sup
      (op_sub (x := g • z j) (by sites [oz j]) (op_sum (s := .univ) fun i => (ht j i).2.2))) m)) :)) fun q m => Op.mem_ker.2 (by rw [Op.mul_apply, Op.mem_ker.1 (kt j m), map_zero])
  have prod {x z} (a : x ∈ 𝒜.Hom 1 E) (o : On (𝒜.sites E')ᶜ x.graph) (b : z ∈ 𝒜.Hom 1 E') : x * z ∈ 𝒜.Hom 1 (E' * E) :=
    𝒜.comp_mem (by simpa [mul_comm E] using twist_mem a l' (by rw [𝒜.sites_one]; sites) o) b
  exact ⟨fun i => ⟨𝒜.comp_mem mv (sum_mem fun j _ => prod (hs j i).1 (hs j i).2.2 (sub_mem (mz j) (sum_mem fun i _ => (ht j i).1))),
    range_mul_le (h.on i) (by sites) (range_sum_le fun j => Op.range_mul_le.trans (hs j i).2.1)⟩, fun i => ⟨𝒜.comp_mem mv (sum_mem fun j _ => prod (mx j) (ox' j) (ht j i).1),
    range_mul_le (k.on i) (by sites) (range_sum_le fun j => range_mul_le (k.on i) (by sites [ox j]) (ht j i).2.1)⟩⟩

end Splits

theorem ker_mul (a : On U x.graph) (b : On Uᶜ y.graph) : (x * y).ker = x.ker ⊔ y.ker := by
  have k := Twigs.ker_mem a; have l := Twigs.ker_mem b
  have e (z : Op K) : (mat (.of fun _ _ : Unit => z)).ker = z.ker := by ext; simp [funext_iff]
  refine le_antisymm (fun v m => ?_) (sup_le (by rw [(Twigs.commute a b).eq]; exact fun v m => by simp [Op.mem_ker.1 m]) fun v m => by simp [Op.mem_ker.1 m])
  obtain ⟨u, i, j⟩ := mem_image.1 ((image_inf (f := mat (.of fun _ _ : Unit => y)) (A := ⊤) (On.indep_compl k (Twigs.hasMap_mat fun _ _ => b)).symm .top_left).ge
    (Lin.Sub.mem_inf.2 ⟨mem_image.2 ⟨v, trivial, rfl⟩, by simpa using m⟩))
  exact Lin.Sub.mem_sup.2 ⟨u, i.2, v - u, by rw [← e, Small.mem_ker, map_sub, j, sub_self], by simp⟩

end SteinbergForms.Cycle.Small
