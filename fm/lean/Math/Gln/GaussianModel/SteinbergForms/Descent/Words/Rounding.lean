import Gln.GaussianModel.SteinbergForms.Descent.Words.Terms
import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.Rounding

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Finset MeasureTheory _root_.SteinbergForms.Cycle
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P A A' I I' ν : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {U V : Set Site}
  [Fintype A] [Fintype A'] [Fintype I] [Fintype I'] [Fintype ν] {E co co' ξ : Ω.Sub Unit} {v κ κ' : ℝ} {T T' : Stop Ω G P Unit} {Y Y' : Term Ω G P Unit Unit}
  {p p' : List (Stop Ω G P Unit)} {N : Tuple Ω G P Unit} {X X' : Obj Ω} {e : G → ℝ} {r : ℕ}
set_option linter.unusedSectionVars false

def Low (e : G → ℝ) (r : ℕ) (χ : A → A' → G → ℝ) : Prop := (∀ a b, Integrable fun g => e g * χ a b g) ∧ (Matrix.of fun a b => ∫ g, e g * χ a b g).rank ≤ r

theorem Low.comb {B B' : Type} [Fintype B] [Fintype B'] {χ : A → A' → G → ℝ} (h : Low e r χ) (p : B → I → ℝ) (q : B' → I' → ℝ) (f : B → I → A) (f' : B' → I' → A') :
    Low e r fun a b g => ∑ i, ∑ j, p a i * q b j * χ (f a i) (f' b j) g := by
  classical
  simp only [Low, ← Fintype.sum_prod_type', mul_sum, mul_left_comm (e _)]
  refine ⟨fun _ _ => integrable_finsetSum _ fun _ _ => (h.1 ..).const_mul _, le_of_eq_of_le (congrArg _ (Matrix.ext fun a b => ?_))
    ((Matrix.rank_mul_le_left _ (.of fun y b => ∑ j, if f' b j = y then q b j else 0)).trans
      ((Matrix.rank_mul_le_right (.of fun a x => ∑ i, if f a i = x then p a i else 0) _).trans h.2))⟩
  rw [Matrix.of_apply, integral_finsetSum _ fun _ _ => (h.1 ..).const_mul _, Fintype.sum_prod_type_right, Matrix.mul_apply]
  simp only [Matrix.of_apply, mul_sum]; rw [sum_comm (s := (univ : Finset A'))]; refine sum_congr rfl fun j _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]; simp only [Matrix.mul_apply, Matrix.of_apply, sum_mul]
  rw [sum_comm]; simp [integral_const_mul]; congr! 1; ring

abbrev closure (E : Ω.Sub Unit) (l : List (Ω.Sub Unit)) := latticeClosure ((E ⊓ ·) '' {D | D ∈ ⊥ :: l})

theorem of_closure {l} (m : ξ ∈ closure E l) (e : On U E) (h : ∀ D ∈ l, On U D) : ξ ≤ E ∧ On U ξ := latticeClosure_min (t := {a | a ≤ E ∧ On U a})
  (Set.forall_mem_image.2 fun D m => ⟨inf_le_left, Class.inf _ e (List.forall_mem_cons.2 ⟨Class.bot _, h⟩ D m)⟩)
  ⟨fun _ a _ b => ⟨sup_le a.1 b.1, Class.sup _ a.2 b.2⟩, fun _ a _ b => ⟨inf_le_left.trans a.1, Class.inf _ a.2 b.2⟩⟩ m

theorem Represents.one (y : Represents F Y X T co κ U) (d : Disjoint U (sitesOf p)) (l : ξ ≤ spaces (T :: p)) (o : On (T.sites ∪ sitesOf p) ξ) :
    exc (Y.top ⊓ spaces p) (Y.rel ⊔ ξ) = (X * mid (spaces p) co ξ).dim * κ := by
  have ⟨_, _, _, _⟩ := y.lies; have := on_spaces p
  rw [dim_mid (E := spaces p) (le_inf_iff.1 l).2 (by sites) (by sites)]; simpa only [bot_sup_eq] using y.exc_eq (E := spaces p) (by sites) (Class.bot _) (le_inf_iff.1 l).1 (by sites)

theorem Represents.two (y : Represents F Y X T co κ U) (z : Represents F Y' X' T' co' κ' V) (a : Disjoint U V)
    (b : Disjoint (U ∪ V) (sitesOf p ∪ N.sites ∪ sitesOf p')) {g} : letI E := spaces (T :: p) ⊓ N.space ⊓ spaces (T' :: p')
      ξ ∈ closure E (links T p N 1 ++ links T' p' N g) →
        exc (Y.top ⊓ E ⊓ Y'.top) (Y.rel ⊔ ξ ⊔ Y'.rel) = (X * (mid (spaces p ⊓ N.space ⊓ spaces p') (co ⊔ co') ξ * X')).dim * (κ * κ') := fun m => by
  have ⟨_, _, _, _⟩ := y.lies; have ⟨_, _, _, i⟩ := z.lies; have s := y.valid.sites; have s' := z.valid.sites
  have := on_spaces p; have := on_spaces p'; have := N.on_space; have := T.on_space; have := T'.on_space; have r := z.valid.on_rel; have t := z.valid.on_source
  simp only [y.stop, z.stop] at s s' t
  have ⟨l, o⟩ := of_closure (U := T.sites ∪ sitesOf p ∪ N.sites ∪ (T'.sites ∪ sitesOf p' ∪ N.sites)) m (by simp only [spaces_cons]; sites)
    (List.forall_mem_append.2 ⟨fun _ m => On.inl (Joint.on_links m), fun _ m => On.inr (Joint.on_links m)⟩)
  simp only [spaces_cons, le_inf_iff] at l
  have one := y.exc_eq (E := Y'.top ⊓ (spaces p ⊓ N.space ⊓ spaces p')) (Z := Y'.rel) (by rw [top_eq, z.stop]; sites) (by sites) l.1.1.1 (by sites)
  have two := z.exc_eq (E := X.top ⊓ (spaces p ⊓ N.space ⊓ spaces p')) (Z := X.rel ⊔ co) (by sites) (by sites) l.2.1 (by sites)
  rw [dim_mid₂ (by simp [l]) (by sites) (by sites) ⟨show Indep _ _ by sites, show Indep _ _ by sites⟩ (.sup_right (by sites) (.sup_right (by sites) i)) (by sites),
    mul_comm κ, ← mul_assoc]
  refine .trans (congrArg₂ exc ?_ ?_) (one.trans (congrArg (· * κ) (.trans (congrArg₂ exc ?_ ?_) (two.trans (congrArg (· * κ') (congrArg₂ exc ?_ ?_))))))
  · simp only [top_eq, y.stop, z.stop, spaces_cons]; ac_rfl
  all_goals ac_rfl

variable (F e r v) in
def Rounds (L : ℕ) (p : Bool → List (Stop Ω G P Unit)) (N : ν → Tuple Ω G P Unit) (w : ν → ℝ) (C : ℝ) : Prop :=
  ∀ {A : Bool → Type} [∀ b, Fintype (A b)] (Y : ∀ b, A b → Term Ω G P Unit Unit) (U : Bool → Set Site) (s : ∀ b, A b → ℝ) {η}, 0 < η → C * η ≤ 1 →
    (∀ b, (U b).Countable ∧ IsPath F v (U b) (p b) ∧ ∀ a, 0 < s b a ∧ s b a ≤ 1 ∧ (Y b a).NearlyFlat F (U b) v L (s b a) η) →
    Disjoint (U false ∪ sitesOf (p false)) (U true ∪ sitesOf (p true)) → (∀ b x, Disjoint (U b ∪ sitesOf (p b)) (N x).sites) → ∃ χ, Low e r χ ∧ ∀ a b g,
      letI X := Y false a; letI Y := Y true b; letI δ := η * (s false a * units (p false)) * (s true b * units (p true))
      (∀ x, letI E := spaces (X.toStop :: p false) ⊓ (N x).space ⊓ spaces (Y.toStop :: p true)
        Modular E (links X.toStop (p false) (N x) 1 ++ links Y.toStop (p true) (N x) g) (δ * (N x).unit) fun ξ => exc (X.top ⊓ E ⊓ Y.top) (X.rel ⊔ ξ ⊔ Y.rel)) →
      |χ a b g - ∑ x, w x * (X.along (p false)).pairing (Y.along (p true)) (N x) id 1 id fun _ => g| ≤ C * δ

variable [DecidableEq I] {π : LetterRoles I} {tail : A → List I} {B η : ℝ} {C : Class Ω}

variable (F T co U v) in
structure Stage.Hangs (X : Stage π tail B η C) (L : ℕ) : Prop where
  sites : X.priv ∪ X.mark ⊆ U ∧ Disjoint X.priv X.mark ∧ T.sites ⊆ X.mark ∧ On X.mark co
  mem (a : π.Piece) : (X.part a).In F.const.toClass
  paths {p : List (Stop Ω G P Unit)} : IsPath F v U p → p.length ≤ L → ∀ a ∈ closure (spaces (T :: p)) (edges T p), letI M := mid (spaces p) co
    On (T.sites ∪ sitesOf p) a ∧ a ≤ spaces (T :: p) ∧ X.Off (M a) ∧ X.Steps (M a) (units p) ∧
      ∀ b ∈ closure (spaces (T :: p)) (edges T p), ∀ t, square (fun x => (X.N t * M x).dim) a b ≤ 0

theorem square_congr {f g : Ω.Sub Unit → ℝ} {l a b} (x : a ∈ closure E l) (y : b ∈ closure E l) (h : ∀ x ∈ closure E l, f x = g x * κ) (le : square g a b * κ ≤ η) :
    f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b + η := by
  rw [h _ x, h _ y, h _ (isSublattice_latticeClosure.1 x y), h _ (isSublattice_latticeClosure.2 x y)]; unfold square at le; linarith

theorem combine {f f' u u' : I' → ℝ} {χ : I' → I' → ℝ} {d : I' → I' → ν → ℝ} {w n l : ν → ℝ} {c δ} (b : ∀ a, |f a| ≤ c) (b' : ∀ a, |f' a| ≤ c) (p : ∀ a, 0 < u a)
    (p' : ∀ a, 0 < u' a) (k : 0 < κ) (one : ∀ a b, |χ a b - ∑ x, w x * (d a b x * (κ * κ) / n x)| ≤ δ * (u a * κ * (u' b * κ)))
    (two : ∀ x, |∑ a, ∑ b, f a * (f' b * (d a b x / u a / u' b)) - l x| ≤ η) :
    |∑ a, ∑ b, f a / (u a * κ) * (f' b / (u' b * κ)) * χ a b - ∑ x, w x / n x * l x| ≤ Fintype.card I' ^ 2 * (c * c * δ) + (∑ x, |w x / n x|) * η := by
  refine (abs_sub_le _ (∑ x, w x / n x * ∑ a, ∑ b, f a * (f' b * (d a b x / u a / u' b))) _).trans (add_le_add ?_ ?_); swap
  · rw [← sum_sub_distrib, sum_mul]; exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => by grw [← mul_sub, abs_mul, two])
  simp only [← Fintype.sum_prod_type', mul_sum]; rw [Fintype.sum_prod_type_right (α₁ := ν), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (c * c * δ) fun ⟨a, z⟩ _ => ?_).trans (by simp [sq]))
  have := p a; have := p' z; have := (abs_nonneg _).trans (b a)
  calc _ = |f a * f' z * (χ a z - ∑ x, w x * (d a z x * (κ * κ) / n x)) / (u a * κ * (u' z * κ))| := by
        rw [mul_sub, sub_div, mul_sum, sum_div]; congr 2; ring; congr! 1; field_simp
    _ ≤ _ := by grw [abs_div, abs_mul, abs_mul, one, b, b', abs_of_pos (by positivity), ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)] <;>
      exact (abs_nonneg _).trans (one ..)

set_option maxHeartbeats 1600000 in
theorem Stage.exists_low [Nonempty ν] (inj : tail.Injective) (all : Set.range tail = {t | t.Sublist π.l}) (B v C₀ : ℝ) (L : ℕ) (p : Bool → List (Stop Ω G P Unit))
    (N : ν → Tuple Ω G P Unit) (w : ν → ℝ) (β : Bool → Type) [∀ b, Fintype (β b)] : ∃ K, ∀ᶠ η in nhds 0, 0 < η → ∀ {F : S.Ground} {C : Class Ω}
      (T : Bool → Stop Ω G P Unit) (co : Bool → Ω.Sub Unit) (Q : Bool → Set Site) (X : ∀ b, β b → Stage π tail B η C), Rounds F v e r L p N w C₀ →
      (∀ b, (Q b).Countable ∧ (T b).IsSlim F v ∧ IsPath F v (Q b) (p b) ∧ IsCompl (T b).space (co b) ∧ F.const (co b) ∧ ∀ i, (X b i).Hangs F (Q b) (co b) v (T b) L) →
      Disjoint (Q false ∪ sitesOf (p false)) (Q true ∪ sitesOf (p true)) → (∀ b x, Disjoint (Q b ∪ sitesOf (p b)) (N x).sites) →
      letI E (x) := spaces (T false :: p false) ⊓ (N x).space ⊓ spaces (T true :: p true)
      letI l (x g) := links (T false) (p false) (N x) 1 ++ links (T true) (p true) (N x) g
      letI M (x) := mid (spaces (p false) ⊓ (N x).space ⊓ spaces (p true)) (co false ⊔ co true)
      (∀ i j x g, ∀ a ∈ closure (E x) (l x g), (X false i).Linked (X true j) (M x a) ∧
        ∀ b ∈ closure (E x) (l x g), ∀ t u, square (fun a => ((X false i).N t * (M x a * (X true j).N u)).dim) a b ≤ 0) →
      ∃ χ, Low e r χ ∧ ∀ i j g, |χ i j g - ∑ x, w x / (N x).unit *
        (((X false i).limit 0 * (M x (meets (E x) (l x g)) * (X true j).limit 0)).dim / (X false i).scale / (X true j).scale)| ≤ K * η := by
  obtain ⟨c, c1, size, one, two, near⟩ := ((Filter.eventually_ge_atTop 1).and ((bound_size Ω B inj all).and ((bound_one Ω B inj all ((1 ⊔ |G.vol fun _ => v|) ^ L)).and
    ((bound_two Ω B inj all).and (bound_near Ω B inj all (β false) (β true)))))).exists
  have u₀ := units_pos (p false); have u₁ := units_pos (p true); have c0 := one_pos.trans_le c1
  obtain ⟨D, D1, big⟩ := ((Filter.eventually_ge_atTop 1).and (Filter.eventually_all.2 fun x => Filter.eventually_ge_atTop (1 / (units (p false) * units (p true) * (N x).unit)))).exists
  have small (a) {b : ℝ} (p : 0 < b) : ∀ᶠ η in nhds 0, a * η ≤ b := (Filter.tendsto_id.const_mul a).eventually_le_const (by simpa)
  refine ⟨(Fintype.card π.Piece ^ 2 * (c ^ 4 * |C₀| * D * units (p false) * units (p true)) + (∑ x, |w x / (N x).unit|) * c), ?_⟩
  filter_upwards [small (C₀ * D) one_pos] with η η1 η0 F C T co Q X round h apart far link
  choose count slim path compl const hangs using h
  obtain ⟨κ, κ0, κ1, tiny⟩ := ((eventually_le_nhds one_pos).and (Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun i : β b × π.Piece =>
    small (c * (X b i.1).weight i.2) one_pos)).exists_gt
  set R := Q false ∪ sitesOf (p false) ∪ (Q true ∪ sitesOf (p true)) ∪ ⋃ x, (N x).sites with eR
  have sR (b) : Q b ∪ sitesOf (p b) ⊆ R := by cases b; exacts [fun _ m => .inl (.inl m), fun _ m => .inl (.inr m)]
  have sN (x) : (N x).sites ⊆ R := fun _ m => .inr (Set.mem_iUnion_of_mem x m)
  obtain ⟨W, dW, h⟩ := Scalar.exists_pairwise_disjoint (p := fun (_ : Bool) W => W.Countable ∧ Disjoint R W ∧ ∃ c : Ω.Sub Unit, F.const c ∧ On W c ∧ rk c = κ) fun _ U u => by
    obtain ⟨c, a, o, r, -⟩ := exists_hall_matrix Unit F.rich (u.union
      (show R.Countable from (((count _).union (countable_sitesOf _)).union ((count _).union (countable_sitesOf _))).union
      (Set.countable_iUnion (N · |>.countable)))) κ0.le (by simpa) one_pos
    obtain ⟨W, l, w, o⟩ := On.exists_countable o; rw [Set.subset_compl_iff_disjoint_left, Set.disjoint_union_left] at l
    exact ⟨W, w, l.1, w, l.2, c, a, o, r⟩
  choose cW fW Z kZ oZ rZ using h; replace dW : Disjoint (W false) (W true) := dW Bool.false_ne_true; clear_value R; clear eR
  have term (b) (i : β b × π.Piece) : ∃ Y, Represents F Y ((X b i.1).part i.2) (T b) (co b) κ (Q b ∪ W b) :=
    have ⟨s, d, t, o⟩ := (hangs b i.1).sites; have ⟨x, y⟩ := (X b i.1).holds i.2 inj all
    rZ b ▸ exists_term (slim b) (compl b) ⟨(hangs b i.1).mem _, const b, kZ b⟩ ⟨t, Set.subset_union_right.trans s, Set.subset_union_left⟩
      ⟨o, by sites, by sites, by sites [oZ b, fW b, sR b]⟩
  choose Y rep using term
  have path' (b) : IsPath F v (Q b ∪ W b) (p b) := (path b).off (by sites [(path b).disjoint, fW b, sR b])
  have apart' : Disjoint (Q false ∪ W false ∪ sitesOf (p false)) (Q true ∪ W true ∪ sitesOf (p true)) := by sites [fW false, fW true, sR false, sR true]
  have far' (b x) : Disjoint (Q b ∪ W b ∪ sitesOf (p b)) (N x).sites := by sites [far b x, fW b, sN x]
  obtain ⟨χ, low, h⟩ := round Y (fun b => Q b ∪ W b) (fun b i => c * (X b i.1).weight i.2 * κ) (η := D * η) (by positivity) (by linarith) (fun b =>
    ⟨(count b).union (cW b), path' b, fun i => have w0 := (X b i.1).weight_pos i.2; ⟨by positivity, tiny b i, (rep b i).valid, (rep b i).stop ▸ slim b, by
      have := (rep b i).one (p := []) (Set.disjoint_empty _) bot_le (Class.bot _)
      rw [spaces_nil, inf_top_eq, sup_bot_eq, Obj.dim_mul'] at this
      exact this.trans_le (mul_le_mul_of_nonneg_right ((excess_mono₃ inf_le_left le_sup_left).trans (size ..)) κ0.le), fun {q} z n => by
      rw [(rep b i).stop]; intro x m y k
      have h := (hangs b i.1).paths (z.anti Set.subset_union_left) n; have u := units_pos q; have ⟨_, _, _, _⟩ := (hangs b i.1).sites
      refine square_congr m k (fun x m => (rep b i).one z.disjoint (h x m).2.1 (h x m).1) ?_
      grw [one (X b i.1) (mid (spaces q) (co b)) (v := units q) isSublattice_latticeClosure m k (fun x m => ⟨(h x m).2.2.1, (Joint.rk_spaces_le z).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((abs_pow ..).trans_le
          ((pow_le_pow_left₀ (abs_nonneg _) le_sup_right _).trans (pow_le_pow_right₀ le_sup_left n)))) u.le), (h x m).2.2.2.1⟩) (fun Z o => Adds.nonneg (Adds.mul
          (adds_mid ((h x m).2.1.trans inf_le_right)) (by dsimp only [mid, Obj.of]; sites [o.1, (h x m).1, on_spaces q, z.disjoint])
            (by dsimp only [mid, Obj.of]; sites [o.1, (h y k).1, on_spaces q, z.disjoint]))) ((h x m).2.2.2.2 y k), abs_of_pos (by positivity), ← D1]; linarith⟩⟩) apart' far'
  obtain ⟨f, f', bf, bf', near⟩ := near (X false) (X true) fun i j => ⟨_, (link i j (Classical.arbitrary _) 1 _ (meets_mem (List.nil_subset _))).1⟩
  refine ⟨_, low.comb (fun i a => f i a / ((X _ i).weight a * κ)) (fun i a => f' i a / ((X _ i).weight a * κ)) Prod.mk Prod.mk, fun i j g => ?_⟩
  have dim (a b x) {ξ} := (rep false (i, a)).two (rep true (j, b)) (p := p false) (p' := p true) (N := N x) (ξ := ξ) (g := g) (by sites)
    (by sites [far' false x, far' true x, (path' false).disjoint, (path' true).disjoint])
  have key (a b) := h (i, a) (j, b) g fun x => by
    rw [(rep _ _).stop, (rep _ _).stop]; intro y m z n
    have w₀ := (X _ i).weight_pos a; have w₁ := (X _ j).weight_pos b; have u := (N x).unit_pos; have l := link i j x g
    refine square_congr m n (fun _ => dim a b x) ?_
    have ind {A B : Obj Ω} (a : (X _ i).Holds A) (b : (X _ j).Holds B) {y} (m) := have k := (l y m).1
      And.intro (On.indep_compl b.1 k.right.off.2) (show Indep A.top (B * mid (spaces (p false) ⊓ (N x).space ⊓ spaces (p true)) (co false ⊔ co true) y).rel by
        rw [Obj.mul_rel]; sites [a.1, b.1, b.2, k.left.far, k.left.off.1, k.left.off.2])
    grw [two (X _ i) (X _ j) _ isSublattice_latticeClosure m n (fun y m => ⟨(l y m).1.left, (l y m).1.right⟩) (fun A B a b => by
      simp only [mul_comm _ B]
      exact (((adds_mid ((of_closure m (on_univ _) fun _ _ => on_univ _).1.trans (inf_le_inf (inf_le_inf_right _ inf_le_right) inf_le_right))).mul (ind a b m).1 (ind a b n).1).mul
        (ind a b m).2 (ind a b n).2).nonneg) ((l y m).2 z n), abs_of_pos (by positivity)]
    exact (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le c1 ((div_le_iff₀ (by positivity)).1 (big x)))).trans_eq (by ring)
  simp only [fun a b x => pairing_along (rep false a).valid (rep true b).valid ((rep _ _).stop ▸ slim _) ((rep _ _).stop ▸ slim _) (path' _) (path' _) apart'
    ((far' _ x).union_left (far' _ x)), (rep _ _).stop, dim _ _ _ (meets_mem (List.Subset.refl _))] at key
  replace near (x) := near i j _ (link i j x g _ (meets_mem (List.Subset.refl _))).1
  rw [add_mul]; refine combine (bf i) (bf' j) ((X _ i).weight_pos) ((X _ j).weight_pos) κ0 (δ := c ^ 2 * |C₀| * D * units (p false) * units (p true) * η)
    (fun a b => (key a b).trans ?_) near |>.trans_eq (by rw [abs_of_pos η0]; ring)
  have w₀ := (X _ i).weight_pos a; have w₁ := (X _ j).weight_pos b
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans_eq (by ring)

end SteinbergForms.ModuleWords
