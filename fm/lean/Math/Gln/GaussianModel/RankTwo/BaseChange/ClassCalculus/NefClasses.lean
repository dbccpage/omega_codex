import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.IntersectionForm
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.TiltedHeights

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
open scoped RealInnerProductSpace

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {J : Type*} {ι : Type} [Finite ι] {α β γ α' β' : S.SystemClass₂} {t : ℝ} {X Y : Sys (Fun k)} {N A A' C : (Fun k).Sub Unit}

theorem rich (S : Surf k) : S.V.const.Rich := S.V.rich

theorem subsheaf_const {Y : (Fun k).Sub ι} (y : S.V.const Y) : S.V.Subsheaf Y := ⟨S.V.le y, fun i => ((S.V.height i).neutral y).1⟩

@[simp] theorem subsheaf_perm (g) {Y : (Fun k).Sub ι} : S.V.Subsheaf (perm g Y) ↔ S.V.Subsheaf Y := by
  simp +contextual [Variety.Subsheaf, PartialFieldEmb.map_perm]

theorem Fixed.isOver (x : S.Fixed X) : X.Over S.V.const S.V.field := x.over.exists.choose_spec

theorem fixed_sys : S.Fixed (sys N A) ↔ S.V.const N ∧ S.V.field A ∧ 0 < exc N A ∧ S.V.Subsheaf (N ⊓ A) :=
  ⟨fun x => have ⟨n, a, p⟩ := Sys.over_sys.1 x.isOver; ⟨n, a, p, Class.inf _ (S.V.le n) a, fun i => (Change.bdl_and_height_le_deg_mul_rankModulo x i).1⟩,
    fun ⟨n, a, p, s⟩ => (Change.rational_of_subsheaf n a p s).1⟩

theorem Fixed.cls_fst (x : S.Fixed X) (i) : (S.cls X).1 i = S.V.family.deg (fun _ => X) i := Varieties.degree_cls x i

theorem Fixed.cls_fst_sys (x : S.Fixed (sys N A)) (i) : (S.cls (sys N A)).1 i = ht ((S.V.height i).emb (N ⊓ A)) / exc N A :=
  have ⟨n, a, p, s⟩ := fixed_sys.1 x
  (x.cls_fst i).trans (((Change.rational_of_subsheaf n a p s).2 i).antisymm ((div_le_iff₀ p).2 (Change.bdl_and_height_le_deg_mul_rankModulo x i).2))

@[simp] theorem Fixed.one : S.Fixed 1 := Varieties.Rational.one
theorem Fixed.mul (x : S.Fixed X) (y : S.Fixed Y) : S.Fixed (X * Y) := Varieties.Rational.mul x y
theorem Fixed.pow (x : S.Fixed X) (m : ℕ) : S.Fixed (X ^ m) := Varieties.Rational.pow x m
theorem Fixed.prod {s : Finset J} {X : J → _} (x : ∀ j ∈ s, S.Fixed (X j)) : S.Fixed (∏ j ∈ s, X j) := Finset.prod_induction _ _ (fun _ _ => Fixed.mul) .one x

theorem cls_of_not (x : ¬S.Fixed X) : S.cls X = 0 := by rw [← proj_cls, Varieties.cls_of_not x, map_zero]

theorem cls_const (x : X.Over S.V.const S.V.const) : S.Fixed X ∧ S.cls X = 0 := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have ⟨n, a, p⟩ := Sys.over_sys.1 x
  have f := fixed_sys.2 ⟨n, S.V.le a, p, subsheaf_const (Class.inf _ n a)⟩
  refine ⟨f, ?_⟩
  rw [← proj_cls, Varieties.cls_eq_zero fun i => by rw [← f.cls_fst, f.cls_fst_sys, ((S.V.height i).neutral (Class.inf _ n a)).2, zero_div], map_zero]

@[simp] theorem cls_one : S.cls 1 = 0 := (cls_const .one).2

theorem cls_mul (x : S.Fixed X) (y : S.Fixed Y) : S.cls (X * Y) = S.cls X + S.cls Y := by simpa [Pi.mul_def] using congrArg S.proj (Varieties.cls_mul x y)

theorem cls_pow (x : S.Fixed X) (m : ℕ) : S.cls (X ^ m) = (m : ℝ) • S.cls X := by simpa [Pi.pow_def] using congrArg S.proj (Varieties.cls_pow x m)

theorem cls_prod {s : Finset J} {X : J → _} (x : ∀ j ∈ s, S.Fixed (X j)) : S.cls (∏ j ∈ s, X j) = ∑ j ∈ s, S.cls (X j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih => rw [Finset.forall_mem_cons] at x; rw [Finset.prod_cons, Finset.sum_cons, cls_mul x.1 (.prod x.2), ih x.2]

theorem cls_mix {J : Type} [Fintype J] {p : J → ℝ} {Y : J → _} (y : ∀ j, S.Fixed (Y j)) (h : X.IsMix S.V.const p Y) : S.Fixed X ∧ S.cls X = ∑ j, p j • S.cls (Y j) :=
  ⟨(Varieties.Rational.mix (Y := fun j _ => Y j) y (.of_forall fun _ => h) tendsto_const_nhds).1,
    by simpa using congrArg S.proj (Varieties.cls_mix (X := fun _ => X) (Y := fun j _ => Y j) y (.of_forall fun _ => h) tendsto_const_nhds)⟩

theorem exists_cls_smul (X : Sys (Fun k)) (p : 0 ≤ t) : ∃ Y, S.Fixed Y ∧ S.cls Y = t • S.cls X := by
  by_cases x : S.Fixed X
  · obtain ⟨m, l⟩ := exists_nat_gt t
    have z := p.trans_lt l
    have y : ∀ j, S.Fixed (![X ^ m, 1] j) := by simp [x.pow]
    obtain ⟨Y, h⟩ := Sys.exists_isMix (p := ![t / m, 1 - t / m]) S.V.packings (fun j => (y j).isOver.pos) (by simp [div_le_one z, l.le, div_nonneg p]) (by simp)
    exact ⟨Y, by simpa [cls_pow x, smul_smul, z.ne'] using cls_mix y h⟩
  · exact ⟨1, by simp [cls_of_not x]⟩

theorem exists_cls_sum (s : Finset J) (X : J → Sys (Fun k)) {c : J → ℝ} (p : ∀ j ∈ s, 0 ≤ c j) : ∃ Y, S.Fixed Y ∧ S.cls Y = ∑ j ∈ s, c j • S.cls (X j) :=
  Finset.sum_induction _ (fun α => ∃ Y, S.Fixed Y ∧ S.cls Y = α) (fun _ _ ⟨_, x, e⟩ ⟨_, y, f⟩ => ⟨_, x.mul y, by rw [cls_mul x y, e, f]⟩) ⟨1, by simp⟩
    fun j m => exists_cls_smul _ (p j m)

theorem range_cls : Set.range S.cls = S.cls '' {X | S.Fixed X} :=
  subset_antisymm (Set.range_subset_iff.2 fun X => by simpa using exists_cls_smul (S := S) X zero_le_one) (Set.image_subset_range ..)

theorem abs_inner_le (a : 0 ≤ α.1) (b : 0 ≤ β.1) (p : 0 ≤ dot α α) (q : 0 ≤ dot β β) : |⟪α.2, β.2⟫| ≤ (α.1 0 * β.1 1 + α.1 1 * β.1 0) / 2 := by
  simp only [Pi.le_def, Pi.zero_apply, Fin.forall_fin_two] at a b
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro a b
  rw [dot_self] at p q
  have : ‖α.2‖ ^ 2 * ‖β.2‖ ^ 2 ≤ α.1 0 * α.1 1 * (β.1 0 * β.1 1) := by gcongr <;> linarith
  exact (abs_real_inner_le_norm ..).trans (le_of_sq_le_sq (by linarith [sq_nonneg (α.1 0 * β.1 1 - α.1 1 * β.1 0)]) (by positivity))

theorem isClosed_nef : IsClosed {α : S.SystemClass₂ | Nef α} := isClosed_closure

@[simp] theorem nef_cls (X) : Nef (S.cls X) := subset_closure ⟨X, rfl⟩

namespace Nef

theorem of_tendsto {l : Filter J} [l.NeBot] {f : J → S.SystemClass₂} (h : Tendsto f l (𝓝 α)) (n : ∀ᶠ j in l, Nef (f j)) : Nef α := isClosed_nef.mem_of_tendsto h n

theorem exists_tendsto (n : Nef α) : ∃ X : ℕ → _, (∀ j, S.Fixed (X j)) ∧ Tendsto (fun j => S.cls (X j)) atTop (𝓝 α) := by
  rw [Nef, range_cls, mem_closure_iff_seq_limit] at n
  obtain ⟨f, m, t⟩ := n
  choose X x e using m
  exact ⟨X, x, by simpa only [e]⟩

theorem exists_near (n : Nef α) (p : 0 < t) : ∃ X, S.Fixed X ∧ ‖S.cls X - α‖ < t :=
  have ⟨_, x, l⟩ := n.exists_tendsto
  have ⟨j, h⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 l).eventually_lt_const p).exists
  ⟨_, x j, h⟩

@[elab_as_elim] theorem induction {P : S.SystemClass₂ → Prop} (n : Nef α) (closed : IsClosed {α | P α}) (of : ∀ X, S.Fixed X → P (S.cls X)) : P α :=
  have ⟨_, x, l⟩ := n.exists_tendsto
  closed.mem_of_tendsto l (.of_forall fun j => of _ (x j))

@[simp] theorem zero : Nef (0 : S.SystemClass₂) := cls_one (S := S) ▸ nef_cls 1

theorem add (a : Nef α) (b : Nef β) : Nef (α + β) :=
  have ⟨_, x, l⟩ := a.exists_tendsto
  have ⟨_, y, m⟩ := b.exists_tendsto
  of_tendsto (l.add m) (.of_forall fun j => cls_mul (x j) (y j) ▸ nef_cls _)

theorem smul (a : Nef α) (p : 0 ≤ t) : Nef (t • α) :=
  have ⟨X, _, l⟩ := a.exists_tendsto
  of_tendsto (l.const_smul t) (.of_forall fun j => (exists_cls_smul (S := S) (X j) p).elim fun _ e => e.2 ▸ nef_cls _)

theorem sum {s : Finset J} {f : J → S.SystemClass₂} (h : ∀ j ∈ s, Nef (f j)) : Nef (∑ j ∈ s, f j) := Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem fst_nonneg (a : Nef α) (i) : 0 ≤ α.1 i := a.induction (isClosed_le (by fun_prop) (by fun_prop)) fun _ _ => (Varieties.Nef.cls _).degree_nonneg i

theorem dot_proj_mono (a : Nef α) {ξ η} (l : ξ ≤ η) : dot α (S.proj ξ) ≤ dot α (S.proj η) :=
  a.induction (isClosed_le (by fun_prop) (by fun_prop)) fun _ _ => by simpa only [dot_cls_proj] using Varieties.inter_mul_mono l (.of (.cls _)) |>.trans_eq (congrArg _ (mul_comm ..)) |>.trans_eq' (congrArg _ (mul_comm ..))

theorem dot_nonneg (a : Nef α) (b : Nef β) : 0 ≤ dot α β :=
  b.induction (isClosed_le (by fun_prop) (by fun_prop)) fun X _ => by simpa using a.dot_proj_mono (Varieties.Nef.cls fun _ => X).nonneg

theorem norm_snd_sq_le (a : Nef α) : ‖α.2‖ ^ 2 ≤ α.1 0 * α.1 1 := by linarith [a.dot_nonneg a, dot_self α]

theorem norm_snd_le (a : Nef α) : ‖α.2‖ ≤ (α.1 0 + α.1 1) / 2 :=
  le_of_sq_le_sq (by linarith [a.norm_snd_sq_le, sq_nonneg (α.1 0 - α.1 1)]) (by linarith [a.fst_nonneg 0, a.fst_nonneg 1])

theorem norm_le (a : Nef α) : ‖α‖ ≤ α.1 0 + α.1 1 := by
  have p := add_nonneg (a.fst_nonneg 0) (a.fst_nonneg 1)
  exact norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg p).2 (by simp [abs_of_nonneg, a.fst_nonneg]), by linarith [a.norm_snd_le]⟩

theorem dot_le (a : Nef α) (b : Nef β) : dot α β ≤ 2 * (α.1 0 * β.1 1 + α.1 1 * β.1 0) := by
  have := (abs_le.1 (abs_inner_le a.fst_nonneg b.fst_nonneg (a.dot_nonneg a) (b.dot_nonneg b))).1
  unfold dot; linarith

end Nef

theorem convex_nef : Convex ℝ {α : S.SystemClass₂ | Nef α} := fun _ a _ b _ _ p q _ => (Nef.smul a p).add (Nef.smul b q)

theorem hodge (p : 0 ≤ dot α α) (β) : dot α α * dot β β ≤ dot α β ^ 2 := by
  by_cases z : α.1 0 = 0
  · rw [show dot α α = 0 from le_antisymm (by simp [dot_self, z]) p, zero_mul]; positivity
  have h : dot (α.1 0 • β - β.1 0 • α) (α.1 0 • β - β.1 0 • α) ≤ 0 := by rw [dot_self]; simp [mul_comm]
  simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, dot_comm β α] at h
  refine le_of_mul_le_mul_left ?_ (sq_pos_of_ne_zero z)
  linarith [mul_le_mul_of_nonneg_left h p, sq_nonneg (α.1 0 * dot α β - β.1 0 * dot α α)]

theorem Nef.sq_mul_le (a : Nef α) (b : Nef β) : dot α α * (β.1 0 + β.1 1) ≤ 2 * (α.1 0 + α.1 1) * dot α β := by
  let γ : S.SystemClass₂ := (2 * (α.1 0 + α.1 1)) • α - dot α α • (1, 0)
  have p : 0 ≤ γ.1 := by simp [γ, Pi.le_def, dot_self]; constructor <;> linarith [sq_nonneg ‖α.2‖, sq_nonneg (α.1 0), sq_nonneg (α.1 1)]
  have q : 0 ≤ dot γ γ := by simp [γ]; nlinarith [sq_nonneg (dot α α)]
  have : 0 ≤ dot γ β := by unfold dot; linarith [(abs_le.1 (abs_inner_le p b.fst_nonneg q (b.dot_nonneg b))).2]
  simp [γ] at this; linarith

structure IsNefLe (α β : S.SystemClass₂) : Prop where
  fst (i) : α.1 i ≤ β.1 i
  dot {γ : S.SystemClass₂} : Nef γ → dot γ α ≤ dot γ β

@[inherit_doc] scoped infix:50 " ≼ " => IsNefLe

theorem Nef.nonneg (a : Nef α) : 0 ≼ α := ⟨a.fst_nonneg, fun n => by simpa using n.dot_nonneg a⟩

theorem proj_mono {ξ η} (l : ξ ≤ η) : S.proj ξ ≼ S.proj η := ⟨fun i => Varieties.degree_mono i l, fun n => n.dot_proj_mono l⟩

namespace IsNefLe

@[refl, simp] theorem refl (α : S.SystemClass₂) : α ≼ α := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
theorem of_eq (e : α = β) : α ≼ β := e ▸ .refl _
@[trans] theorem trans (a : α ≼ β) (b : β ≼ γ) : α ≼ γ := ⟨fun i => (a.fst i).trans (b.fst i), fun n => (a.dot n).trans (b.dot n)⟩
instance : IsTrans S.SystemClass₂ IsNefLe := ⟨fun _ _ _ => trans⟩
theorem antisymm (a : α ≼ β) (b : β ≼ α) : α = β := ext_dot (le_antisymm a.fst b.fst) fun X => (a.dot (nef_cls X)).antisymm (b.dot (nef_cls X))
@[gcongr] theorem add (a : α ≼ α') (b : β ≼ β') : α + β ≼ α' + β' := ⟨fun i => add_le_add (a.fst i) (b.fst i), fun n => by simpa using add_le_add (a.dot n) (b.dot n)⟩

@[gcongr] theorem smul (a : α ≼ β) (p : 0 ≤ t) : t • α ≼ t • β :=
  ⟨fun i => mul_le_mul_of_nonneg_left (a.fst i) p, fun n => by simpa using mul_le_mul_of_nonneg_left (a.dot n) p⟩

@[gcongr] theorem sum {s : Finset J} {f g : J → S.SystemClass₂} (h : ∀ j ∈ s, f j ≼ g j) : ∑ j ∈ s, f j ≼ ∑ j ∈ s, g j :=
  ⟨fun i => by simpa [Prod.fst_sum] using Finset.sum_le_sum fun j m => (h j m).fst i, fun n => by simpa using Finset.sum_le_sum fun j m => (h j m).dot n⟩

theorem congr (a : α ≼ β) (e : β - α = β' - α') : α' ≼ β' := by
  obtain rfl : β' = α' + β - α := by rw [add_sub_assoc, e]; abel
  exact ⟨fun i => by simp; linarith [a.fst i], fun n => by simp; linarith [a.dot n]⟩

theorem left (a : α + β ≼ γ) (n : Nef β) : α ≼ γ := (n.nonneg.congr (by abel)).trans a

theorem right (a : α + β ≼ γ) (n : Nef α) : β ≼ γ := left (add_comm α β ▸ a) n

end IsNefLe

theorem cls_pieces (x : S.Fixed (sys N A)) (c : S.V.const C) (l : C ≤ N) :
    exc C A • S.cls (sys C A) + exc N (A ⊔ C) • S.cls (sys N (A ⊔ C)) ≼ exc N A • S.cls (sys N A) := by
  have p := (fixed_sys.1 x).2.2.1
  refine ((proj_mono (Varieties.cls_pieces (C := fun _ => C) x (.of_forall fun _ => ⟨c, l⟩) tendsto_const_nhds)).smul p.le).congr ?_
  simp [smul_smul, mul_sub, mul_div_cancel₀ _ p.ne', Hulls.exc_sup_eq_sub_of_le l]

theorem Fixed.sub (x : S.Fixed X) (h : Y.IsSub S.V.const X) (p : 0 < Y.rank) : S.Fixed Y :=
  (Varieties.Rational.of_share x (div_pos p x.isOver.pos) (.of_forall fun _ => ⟨h, (div_mul_cancel₀ _ x.isOver.pos.ne').le⟩)).1

theorem cls_sub (x : S.Fixed X) (h : Y.IsSub S.V.const X) : Y.rank • S.cls Y ≼ X.rank • S.cls X := by
  obtain ⟨C, N, A, c, l, rfl, rfl⟩ := h
  simpa using (cls_pieces x c l).left ((nef_cls _).smul (exc_nonneg ..))

theorem cls_ideal (x : S.Fixed X) (h : Y.IsSub S.V.const X) (e : Y.rank = X.rank) : S.cls Y ≼ S.cls X := by
  simpa [e, x.isOver.pos.ne'] using (cls_sub x h).smul (inv_nonneg.2 X.rank_nonneg)

theorem cls_covers (x : S.Fixed X) (h : Sys.Covers S.V.const 0 X Y) : S.cls Y ≼ S.cls X := by
  by_cases y : S.Fixed Y
  · simpa using proj_mono ((Varieties.covers_of_zero (.of_forall fun _ => h)).cls_le x y)
  · exact cls_of_not y ▸ (nef_cls X).nonneg

theorem cls_incl (x : S.Fixed X) (y : Y.Over S.V.const S.V.field) (h : ∀ ε > 0, Sys.Incl S.V.const ε Y X) : S.Fixed Y ∧ S.cls Y ≼ S.cls X :=
  have i : S.V.family.Incl (fun _ => Y) fun _ => X := fun ε e => .of_forall fun _ => h ε e
  ⟨i.rational (.of_forall fun _ => y) x, by simpa using proj_mono (i.cls_le (.of_forall fun _ => y) x)⟩

end RankTwoForms.Surf
