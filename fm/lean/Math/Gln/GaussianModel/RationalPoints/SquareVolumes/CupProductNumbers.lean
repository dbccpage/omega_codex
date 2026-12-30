import Gln.GaussianModel.RationalPoints.SquareVolumes.Volume
import Gln.GaussianModel.RationalPoints.SquareVolumes.FourAxes

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Herm Rules Sum ComplexConjugate
open Point hiding push
variable {k : Type} [Field k] [Ground k] {I ι κ σ τ : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] {L L' : Lin} [World L] [World L'] [Sheaves L]
  [Places L] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L'] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] {Λ : Flat c L'}
  [Λ.emb.KeepsScalars k] {P P' : σ → Point k L'} {Q Q' : τ → Point k L'} {l : Filter I} {R₁ R₂ S₁ S₂ : Point k L'}

def Same (P R : Point k L') : Prop := ∃ g, P = R.copy g

theorem Same.refl (P : Point k L') : Same P P := ⟨1, by simp⟩
theorem Same.symm : Same R₁ R₂ → Same R₂ R₁ := fun ⟨g, e⟩ => ⟨g⁻¹, by simp [e, ← copy_mul]⟩
theorem Same.trans : Same R₁ R₂ → Same R₂ S₁ → Same R₁ S₁ := fun ⟨g, e⟩ ⟨g', e'⟩ => ⟨g * g', by rw [e, e', copy_mul]⟩

theorem exists_sites (h : OnDistinctSites P) : ∃ T : σ → Set Site, (∀ j, (T j).Countable ∧ On (T j) (P j line)) ∧ Pairwise fun a b => Disjoint (T a) (T b) := by
  choose! S u v using fun a b (n : a ≠ b) => h n
  choose T l t using fun a => On.exists_countable (On.iInter fun b : {b // a ≠ b} => On.inter (u a b b.2) (v b a b.2.symm))
  exact ⟨T, t, fun a b n => Set.disjoint_left.2 fun s x y => (Set.mem_iInter.1 (l b y) ⟨a, n.symm⟩).2 (Set.mem_iInter.1 (l a x) ⟨b, n⟩).1⟩

theorem exists_perm {A : Set Site} (n : A.Countable) (o : ∀ j, On Aᶜ (P j line)) (o' : ∀ j, On Aᶜ (P' j line)) (h : OnDistinctSites P) (h' : OnDistinctSites P')
    (s : ∀ j, Same (P' j) (P j)) : ∃ g : Equiv.Perm Site, (∀ s ∈ A, g s = s) ∧ ∀ j, P' j = (P j).copy g := by
  choose g e using s
  obtain ⟨T, t, d⟩ := exists_sites h
  obtain ⟨T', t', d'⟩ := exists_sites h'
  obtain ⟨f, q⟩ := Site.exists_glue (T := fun j : Option σ => j.elim A fun j => T j ∩ Aᶜ ∩ g j ⁻¹' (T' j ∩ Aᶜ))
    (Option.forall.2 ⟨n, fun j => (t j).1.mono fun _ h => h.1.1⟩) (·.elim 1 g)
    (by rintro (_ | a) (_ | b) n; exacts [(n rfl).elim, by grind, by grind, by have := @d a b; grind])
    (by rintro (_ | a) (_ | b) n <;> simp only [Option.elim, Equiv.Perm.coe_one, Set.image_id]; exacts [(n rfl).elim, by grind, by grind, by have := @d' a b; grind])
  refine ⟨f, q none, fun j => Point.ext ?_⟩
  have u : On (g j ⁻¹' (T' j ∩ Aᶜ)) (P j line) := by simpa [e, on_perm] using On.inter (t' j).2 (o' j)
  simpa [e] using (On.congr (On.inter (On.inter (t j).2 (o j)) u) (q j)).symm

theorem exists_placed (h : ∀ j, SharpOver Λ (P j)) : ∃ P' : σ → Point k L', Sharps Λ P' ∧ ∀ j, Same (P' j) (P j) :=
  let ⟨g, i, _⟩ := exists_on_distinct_sites P Set.countable_empty
  ⟨_, ⟨fun j => (h j).copy _, i⟩, fun j => ⟨g j, rfl⟩⟩

theorem exists_placed₂ (h : ∀ j, SharpOver Λ (P j)) (h' : ∀ j, SharpOver Λ (Q j)) :
    ∃ (P' : σ → Point k L') (Q' : τ → Point k L'), Sharps Λ (Sum.elim P' Q') ∧ (∀ j, Same (P' j) (P j)) ∧ ∀ j, Same (Q' j) (Q j) :=
  let ⟨T, s, e⟩ := exists_placed (P := Sum.elim P Q) (Sum.forall.2 ⟨h, h'⟩)
  ⟨T ∘ inl, T ∘ inr, by simpa, Sum.forall.1 e⟩

theorem exists_axes {R : τ → σ → Point k L'} (h : ∀ a j, SharpOver Λ (R a j)) : ∃ (P : τ → σ → Point k L') (F : τ → ℝ → Axis c),
    (∀ a j, Same (P a j) (R a j)) ∧ Pairwise fun a b => Sharps Λ (Sum.elim (P a) (P b)) ∧ WidthsTendstoAtTop (P a) (P b) atTop (F a) (F b) := by
  obtain ⟨T, s, e⟩ := exists_placed (P := fun p : τ × σ => R p.1 p.2) fun _ => h ..
  obtain ⟨S, n, o⟩ := exists_on_family fun j => T j line
  choose F w _ using Axis.exists_wide c Set.countable_empty
  choose g p d using fun i => exists_copies τ Set.countable_empty (F i).countable n (by simp)
  have on (a i j) : On ((F i).copy (g i a)).sitesᶜ (T j line) := On.mono (o j) (by simpa using (d i a).subset_compl_right)
  exact ⟨fun a j => T (a, j), fun a i => (F i).copy (g i a), fun a j => e (a, j), fun a b n =>
    ⟨(congrArg (Sharps Λ) (comp_elim T _ _)).mp (s.comp ((Prod.mk_right_injective a).sumElim (Prod.mk_right_injective b) (by simp [n]))),
      fun i => ⟨by simp only [Sum.forall, elim_inl, elim_inr, on, implies_true, and_self], by simp only [Sum.forall, elim_inl, elim_inr, on, implies_true, and_self],
        by simpa using (p i).pairwise n⟩, tendsto_atTop_mono w tendsto_id, tendsto_atTop_mono w tendsto_id⟩⟩

namespace Sharps
variable (h : Sharps Λ (Sum.elim P Q))
include h

theorem meets {F G : I → Axis c} (a : WidthsTendstoAtTop P Q l F G) :
    Meets k (secs Λ P F) (secs Λ Q G) (widths l F * widths l G) (corner Λ P Q) :=
  meets_of (fun N N' => ↑fun i => (F i).width * (G i).width - (F i).width * degree Q N' - (G i).width * degree P N) (h.volume_eq a)

theorem corner_congr (h' : Sharps Λ (Sum.elim P' Q')) (p : ∀ j, Same (P' j) (P j)) (q : ∀ j, Same (Q' j) (Q j)) : corner Λ P' Q' = corner Λ P Q := by
  obtain ⟨g, -, e⟩ := exists_perm Set.countable_empty (by simp) (by simp) h.on_distinct_sites h'.on_distinct_sites (Sum.forall.2 ⟨p, q⟩)
  obtain ⟨F, G, a⟩ := exists_wides c P Q
  have a' : WidthsTendstoAtTop P' Q' atTop (fun i => (F i).copy g) fun i => (G i).copy g :=
    ⟨fun i => ⟨fun j => by simpa [e, on_perm] using (a.axes i).on j, fun j => by simpa [e, on_perm] using (a.axes i).on' j,
      by simpa [Set.disjoint_image_iff g.injective] using (a.axes i).disjoint⟩, a.tendsto, a.tendsto'⟩
  have r := ((a.lined h).copy (fun _ => (perm g).toPartialRankEmbedding ⊤) (fun a => .of_forall fun _ => PHom.KeepsScalars.keeps a) (.of_forall fun _ _ => trivial)).2
  simp only [Sum.forall, elim_inl, elim_inr] at e
  ext N
  have v : volume Λ P' Q' atTop (fun i => (F i).copy g) (fun i => (G i).copy g) N = volume Λ P Q atTop F G N := by
    rw [volume, volume, ← r]; congr 2; ext (j | j) i : 2 <;> simp [secs, e]
  rw [h.volume_eq a, h'.volume_eq a'] at v
  have x (N) : degree P' N = degree P N := Complex.ofReal_injective (by simp [h.left.degree_eq, h'.left.degree_eq, e, pairing_copy, (h.left.sharp _).isBundleLine])
  have y (N) : degree Q' N = degree Q N := Complex.ofReal_injective (by simp [h.right.degree_eq, h'.right.degree_eq, e, pairing_copy, (h.right.sharp _).isBundleLine])
  simpa [bulk, x, y] using (Germ.coe_eq.1 v).exists

theorem corner_swap : corner Λ P Q = fun N => corner Λ Q P (push Sum.swap N) := h.isCorner.1.ext (h.swap.isCorner.1.comp_push _) fun N n => by
  obtain ⟨m⟩ := nonempty_model k n
  obtain ⟨F, G, a⟩ := exists_wides c P Q
  have v := a.symm.volume_model h.swap m.swap
  simp only [m.vol_swap, ← a.volume_model h m, h.volume_eq a, h.swap.volume_eq a.symm, bulk_swap] at v
  simpa using (Germ.coe_eq.1 v.symm).exists

theorem corner_tr (z : Z.Seq) : corner Λ P (fun j => (Q j).push (Λ.tr z).toPHom) = fun N => Z.exp z.lim * corner Λ P Q N := by
  have s := h.tr z
  refine s.isCorner.1.ext (h.isCorner.1.map (.mulLeft _)) fun N n => ?_
  obtain ⟨m⟩ := nonempty_model k n
  obtain ⟨w, p⟩ := h.exists_ht_V m
  obtain ⟨w', q⟩ := s.exists_ht_V m
  obtain ⟨F, l, o, -⟩ := exists_axis c (Sum.elim (Sum.elim P Q) (Sum.elim P fun j => (Q j).push (Λ.tr z).toPHom)) Set.countable_empty (max w w')
  have p := (p F (le_of_max_le_left l) fun j => o (inl j)).2
  have q := (q F (le_of_max_le_right l) fun j => o (inr j)).2
  have g := Λ.const_Γ F (Point.pi P m.E₁)
  have a := Λ.C_le_K g
  have b := h.right.mem m.E₂
  have e : m.V Λ P (fun j => (Q j).push (Λ.tr z).toPHom) F = Λ.tr z (m.V Λ P Q F) := by
    simp (disch := in_class) [Model.V, mix, h.right.on_distinct_sites.joint.pi_push _ fun j => (h.right.sharp j).mem, Λ.tr_const z g]
  rw [e, Λ.ht_tr z (mix_mem _ a b) (mix_mem _ (Λ.C_le_neutral g).1 (h.right.bundle_pi _)), h.right.degree_tr] at q
  linear_combination q - Z.exp z.lim * p

theorem sublist {σ' τ' : Type} [Fintype σ'] [Fintype τ'] {e : σ' → σ} {e' : τ' → τ} (i : e.Injective) (i' : e'.Injective) :
    Sharps Λ (Sum.elim (P ∘ e) (Q ∘ e')) ∧
    (∀ j m, first (fun N => (corner Λ (P ∘ e) (Q ∘ e') N : ℂ)) j m = first (fun N => (corner Λ P Q N : ℂ)) (e j) (e' m)) ∧
    ∀ i j m n, second (fun N => (corner Λ (P ∘ e) (Q ∘ e') N : ℂ)) i j m n = second (fun N => (corner Λ P Q N : ℂ)) (e i) (e j) (e' m) (e' n) := by
  have s := elim_comp_map ▸ h.comp (i.sumMap i')
  obtain ⟨F, G, a⟩ := exists_wides c P Q
  exact ⟨s, (h.meets a).comp (a.lined h) (s.meets ⟨fun i => ⟨fun j => by simpa [elim_map] using (a.axes i).on (j.map e e'),
    fun j => by simpa [elim_map] using (a.axes i).on' (j.map e e'), (a.axes i).disjoint⟩, a.tendsto, a.tendsto'⟩)⟩

theorem first_corner (j m) : first (fun N => (corner Λ P Q N : ℂ)) j m = 0 := by
  obtain ⟨s, e, -⟩ := h.sublist (e := fun _ : Unit => j) (e' := fun _ : Unit => m) (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain ⟨T, F, t, p⟩ := exists_axes (Λ := Λ) (R := fun a (_ : Unit) => ![P j, Q m, P j, Q m] a) (by simp [Fin.forall_fin_succ, h.left.sharp, h.right.sharp])
  have q (a b) (n : a ≠ b) := (p n).1.meets (p n).2
  have := (four (A := fun a => secs Λ (T a) (F a)) (fun a => let ⟨b, n⟩ := exists_ne a; (p n).1.right.lined (p n).2.right) (fun a b n => (p n).2.far (p n).1)
    (q 0 1 (by decide)) (q 2 3 (by decide)) (q 0 3 (by decide)) (q 2 1 (by decide)) () ()).1
  rw [s.corner_congr (p (by decide)).1 (t 0) (t 1), s.corner_congr (p (by decide)).1 (t 2) (t 3), s.corner_congr (p (by decide)).1 (t 0) (t 3),
    s.corner_congr (p (by decide)).1 (t 2) (t 1)] at this
  simpa [e, self_eq_neg] using this

end Sharps

variable (Λ) in
@[irreducible] def Ω (R₁ R₂ S₁ S₂ : Point k L') : ℂ :=
  let g := (exists_on_distinct_sites (Sum.elim ![R₁, R₂] ![S₁, S₂]) Set.countable_empty).choose;
  -second (fun N => (corner Λ (fun j => (![R₁, R₂] j).copy (g (inl j))) (fun j => (![S₁, S₂] j).copy (g (inr j))) N : ℂ)) 0 1 0 1

theorem Sharps.Ω_eq (h : Sharps Λ (Sum.elim P Q)) {i j m n} (p₁ : Same (P i) R₁) (p₂ : Same (P j) R₂) (q₁ : Same (Q m) S₁) (q₂ : Same (Q n) S₂)
    (x : i ≠ j := by decide) (y : m ≠ n := by decide) : Ω Λ R₁ R₂ S₁ S₂ = -second (fun N => (corner Λ P Q N : ℂ)) i j m n := by
  obtain ⟨s, -, e⟩ := h.sublist (e := ![i, j]) (e' := ![m, n]) (by simpa) (by simpa)
  have d := (exists_on_distinct_sites (Sum.elim ![R₁, R₂] ![S₁, S₂]) Set.countable_empty).choose_spec.1
  unfold Ω
  generalize Exists.choose _ = g at d ⊢
  have t : ∀ a, Same ((Sum.elim ![R₁, R₂] ![S₁, S₂] a).copy (g a)) (Sum.elim (P ∘ ![i, j]) (Q ∘ ![m, n]) a) :=
    fun a => .trans ⟨_, rfl⟩ (.symm (by revert a; simp [*]))
  have s' : Sharps Λ _ := ⟨fun a => (t a).elim fun g e => e ▸ (s.sharp a).copy g, d⟩
  rw [← elim_comp_inl_inr fun a => Point.copy ..] at s'
  exact congrArg Neg.neg (.trans (congrArg (fun χ : _ → ℝ => second (fun N => (χ N : ℂ)) 0 1 0 1) (s.corner_congr s' (fun a => t (inl a)) fun a => t (inr a))) (e 0 1 0 1))

section
variable (r₁ : SharpOver Λ R₁) (r₂ : SharpOver Λ R₂) (s₁ : SharpOver Λ S₁) (s₂ : SharpOver Λ S₂)
include r₁ r₂ s₁ s₂

theorem exists_pairs : ∃ P Q : Fin 2 → Point k L', Sharps Λ (Sum.elim P Q) ∧ Same (P 0) R₁ ∧ Same (P 1) R₂ ∧ Same (Q 0) S₁ ∧ Same (Q 1) S₂ :=
  let ⟨P, Q, h, p, q⟩ := exists_placed₂ (P := ![R₁, R₂]) (Q := ![S₁, S₂]) (Fin.forall_fin_two.2 ⟨r₁, r₂⟩) (Fin.forall_fin_two.2 ⟨s₁, s₂⟩)
  ⟨P, Q, h, p 0, p 1, q 0, q 1⟩

theorem Ω_congr {R₁' R₂' S₁' S₂'} (a : Same R₁ R₁') (b : Same R₂ R₂') (a' : Same S₁ S₁') (b' : Same S₂ S₂') : Ω Λ R₁' R₂' S₁' S₂' = Ω Λ R₁ R₂ S₁ S₂ := by
  obtain ⟨P, Q, h, p₁, p₂, q₁, q₂⟩ := exists_pairs r₁ r₂ s₁ s₂
  rw [h.Ω_eq p₁ p₂ q₁ q₂, h.Ω_eq (p₁.trans a) (p₂.trans b) (q₁.trans a') (q₂.trans b')]

theorem Ω_swap : Ω Λ R₁ R₂ S₂ S₁ = -Ω Λ R₁ R₂ S₁ S₂ := by
  obtain ⟨P, Q, h, p₁, p₂, q₁, q₂⟩ := exists_pairs r₁ r₂ s₁ s₂
  rw [h.Ω_eq p₁ p₂ q₁ q₂, h.Ω_eq p₁ p₂ q₂ q₁, second_swap h.isCorner.1.ofReal]

theorem Ω_symm : Ω Λ S₁ S₂ R₁ R₂ = conj (Ω Λ R₁ R₂ S₁ S₂) := by
  obtain ⟨P, Q, h, p₁, p₂, q₁, q₂⟩ := exists_pairs r₁ r₂ s₁ s₂
  rw [h.Ω_eq p₁ p₂ q₁ q₂, h.swap.Ω_eq q₁ q₂ p₁ p₂, h.swap.corner_swap]
  simp only [second, first, map_neg, ← conj_deriv₂, deriv_push Sum.swap _ _ fun N => (corner Λ P Q N : ℂ), deriv_push]; simp

theorem Ω_tr (z : Z.Seq) : Ω Λ R₁ R₂ (S₁.push (Λ.tr z).toPHom) (S₂.push (Λ.tr z).toPHom) = Z.exp z.lim * Ω Λ R₁ R₂ S₁ S₂ := by
  obtain ⟨P, Q, h, p₁, p₂, q₁, q₂⟩ := exists_pairs r₁ r₂ s₁ s₂
  have t {R S : Point k L'} (s : SharpOver Λ S) : Same R S → Same (R.push (Λ.tr z).toPHom) (S.push (Λ.tr z).toPHom) := fun ⟨g, e⟩ =>
    ⟨g, Point.ext (by simp [e, Point.push_apply _ s.mem, Point.push_apply _ (s.copy g).mem, Λ.tr_perm z g s.mem])⟩
  rw [h.Ω_eq p₁ p₂ q₁ q₂, (h.tr z).Ω_eq (m := 0) (n := 1) p₁ p₂ (t s₁ q₁) (t s₂ q₂), h.corner_tr,
    show (fun N => ((Z.exp z.lim * corner Λ P Q N : ℝ) : ℂ)) = (Z.exp z.lim : ℂ) • fun N => (corner Λ P Q N : ℂ) by ext; simp]
  simp only [second, first, map_smul]; simp

end

theorem Ω_mul {R : Fin 4 → Fin 2 → Point k L'} (h : ∀ a j, SharpOver Λ (R a j)) :
    let ω a b := Ω Λ (R a 0) (R a 1) (R b 0) (R b 1)
    ω 0 1 * ω 2 3 = ω 0 3 * ω 2 1 := by
  obtain ⟨T, F, t, p⟩ := exists_axes h
  have q (a b) (n : a ≠ b) := (p n).1.meets (p n).2
  have e (a b) (n : a ≠ b) := (p n).1.Ω_eq (t a 0) (t a 1) (t b 0) (t b 1)
  simpa [e] using (four (A := fun a => secs Λ (T a) (F a)) (fun a => let ⟨b, n⟩ := exists_ne a; (p n).1.right.lined (p n).2.right) (fun a b n => (p n).2.far (p n).1)
    (q 0 1 (by decide)) (q 2 3 (by decide)) (q 0 3 (by decide)) (q 2 1 (by decide)) 0 1).2

variable (Λ P Q) in
def index (B : σ → τ → ℂ) : ℝ := (∑ j, ∑ l, ∑ i, ∑ m,
  (B j l * conj (B i m) * ((P j).pairing (P i) * (Q m).pairing (Q l)) + B j l * B i m * Ω Λ (P j) (P i) (Q l) (Q m))).re

theorem Sharps.corner_eq (h : Sharps Λ (Sum.elim P Q)) (N) :
    corner Λ P Q N = degree P (block inl N) * degree Q (block inr N) - index Λ P Q fun j l => N (inl j) (inr l) := by
  have p := h.left.sharp
  have q := h.right.sharp
  have s := second_swap h.isCorner.1.ofReal
  have e (i j m n) : Ω Λ (P i) (P j) (Q m) (Q n) = -second (fun N => (corner Λ P Q N : ℂ)) i j m n := by
    obtain rfl | y := eq_or_ne m n
    · rw [self_eq_neg.1 (Ω_swap (p i) (p j) (q m) (q m)), ← s, self_eq_neg.1 (s i j m m)]
    obtain rfl | x := eq_or_ne i j
    · rw [Ω_symm (q m) (q n) (p i) (p i), self_eq_neg.1 (Ω_swap (q m) (q n) (p i) (p i)), self_eq_neg.1 ((second_comm ..).trans (s i i n m))]; simp
    exact h.Ω_eq (.refl _) (.refl _) (.refl _) (.refl _) x y
  simp only [h.quadric.eq h.left.degree_eq h.right.degree_eq N, h.first_corner, index, e, mul_neg, ← sub_eq_add_neg]; simp

end GaussianFoundations.Points.Square
