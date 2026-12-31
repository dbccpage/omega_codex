import Gln.GaussianModel.SteinbergForms.Descent.Samples.ExactSequences
import Gln.GaussianModel.SteinbergForms.Descent.Samples.NarrowComplex

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Finset
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {h n s d m : ℕ} {γ η θ a b : ℝ} {Z V R A : Set Site} {C : CoinSiteAssignment Ω (Coin h n s)} {P : Class Ω} {B : FreeIntComplex}
  {ω : Oper Ω B (Finset (Coin h n s)) (Vertex h n s)} {G : Cx Ω (Finset (Coin h n s))}

variable (C R) in
def sitesOf : Vertex h n s →o Set Site :=
  ⟨fun v => R ∪ ⋃ k ∈ used v, C.sites k, fun _ _ l => Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left (used.mono l))⟩

variable (C V) in
def roomy : Filter (Set Site) := Site.large.map (· \ (V ∪ ⋃ k, C.sites k))

instance : CountableInterFilter (roomy V C) := inferInstanceAs (CountableInterFilter (Filter.map ..))

theorem roomy_subset (c : A.Countable) : ∀ᶠ R in roomy V C, A \ (V ∪ ⋃ k, C.sites k) ⊆ R := (Site.eventually_subset c).mono fun _ => Set.sdiff_subset_sdiff_left

theorem roomy_countable : ∀ᶠ R in roomy V C, R.Countable ∧ Disjoint R (V ∪ ⋃ k, C.sites k) :=
  ⟨∅, by simp, fun _ _ c => ⟨c.mono Set.sdiff_subset, Set.disjoint_sdiff_left⟩⟩

variable (C R G) in
def Lies : Prop := G.In fun _ => On (R ∪ ⋃ k, C.sites k)

theorem roomy_lies (g : G.In fun _ => On Vᶜ) : ∀ᶠ R in roomy V C, Lies R C G := eventually_countable_forall.2 fun m => eventually_all.2 fun S => by
  obtain ⟨A, _, c, _⟩ := On.exists_countable (g m S)
  filter_upwards [roomy_subset c] with R _; sites

theorem CubeSample.lies (H : CubeSample γ η Z C ω) (g : G.In C.cls) (o : Lies R C G) (z : Z ⊆ R) : (ω.act G).In fun v => On (sitesOf R C v) :=
  H.liesOn (fun m S => ⟨g m S, o m S⟩) fun v x => by
    change _ → x ∈ R ∪ _; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_iUnion]; grind

variable (γ η Z V C P ω) in
structure Setting : Prop where
  honest : CubeSample γ η Z C ω
  movable (k) : Movable (C.sites k) P
  off : P ≤ On Zᶜ
  spare : P ≤ On Vᶜ
  apart : Disjoint Z V
  small {W : Set Site} {r : ℝ} : W.Countable → 0 < r → r ≤ 1 → ∃ X : Ω.Sub Unit, P X ∧ On Wᶜ X ∧ rk X = r

variable (m γ Z R C P ω) in
structure Slice (ρ : Rep Ω (Vertex h n s)) where
  G : Cx Ω (Finset (Coin h n s))
  θ : ℝ
  unused : Set Site
  infinite : unused.Infinite
  subset : unused ⊆ R
  apart : Disjoint Z unused
  fresh : Disjoint (⋃ k, C.sites k) unused
  isIn : G.In (C.within P)
  lies : Lies (R \ unused) C G
  small : |θ| ≤ 1 / 2
  pos : 0 < (base γ C).mass (obj C G)
  narrow : (m + 1) * dev (base γ C) θ (obj C G) ≤ (base γ C).mass (obj C G)
  total_le : (ω.act G).dg.total ≤ 1
  liesOn : ρ.LiesOn (sitesOf R C)
  total : ρ.total = 1
  rank : ∀ A ∈ adm (sitesOf R C), (ω.act G).dg.rank A = (ω.act G).dg.total * ‖value ρ.f A‖

variable (m γ a Z V C P ω G) in
def Sliced : Prop := ∀ᶠ R in roomy V C, ∃ (k : ℕ) (p : Fin k → ℝ) (ρ : Fin k → Rep Ω (Vertex h n s)), 0 ≤ p ∧ (∀ t, Nonempty (Slice m γ Z R C P ω (ρ t))) ∧
  |∑ t, p t - (ω.act G).dg.total| ≤ a ∧ ∀ A ∈ adm (sitesOf R C), ∑ t, p t * ‖value (ρ t).f A‖ ≤ (ω.act G).dg.rank A + a

theorem Sliced.mono (H : Sliced m γ a Z V C P ω G) (l : a ≤ b) : Sliced m γ b Z V C P ω G :=
  Eventually.mono H fun _ ⟨k, p, ρ, x, y, z, w⟩ => ⟨k, p, ρ, x, y, z.trans l, fun A c => by linarith [w A c]⟩

theorem total_nonneg {J : Type} [Preorder J] [Fintype J] (D : Dg Ω J) : 0 ≤ D.total := sum_nonneg fun _ _ => exc_nonneg ..

theorem sliced_total : Sliced m γ (ω.act G).dg.total Z V C P ω G := .of_forall fun _ => ⟨0, 0, Fin.elim0, le_rfl, by simp,
  by simp [abs_of_nonneg (total_nonneg _)], fun _ _ => by simpa using! add_nonneg (exc_nonneg ..) (total_nonneg _)⟩

theorem CubeSample.total_le {M} (H : CubeSample γ η Z C ω) (g : G.In (C.within (On Zᶜ))) (b : Bound γ M C) (l : η ≤ 1) :
    (ω.act G).dg.total ≤ Fintype.card (Vertex h n s) * (2 * M) * (base γ C).mass (obj C G) := by
  rw [total_diagram, mul_assoc, ← nsmul_eq_mul]; refine sum_le_card_nsmul _ _ _ fun v _ => ?_
  grw [H.h_le g, h_le_mass, b.mass, mul_le_of_le_one_left (C.size_nonneg G) l, b.size (in_cls g)]; linarith

theorem act_cut {J J' : Type} [Preorder J] [Preorder J'] (T : Oper Ω B J J') (G X) : T.act (Cx.cut G X) = (T.act G).cut X := by
  simp only [Oper.act, Cx.cut]; congr 1; ext; simp [forall_and, and_assoc]; tauto

namespace Setting
variable (S : Setting γ η Z V C P ω) (g : G.In (C.within P))
include S g

theorem isIn : G.In (C.within (On Zᶜ)) := fun m T => ⟨(g m T).1, S.off (g m T).2⟩

omit g in
theorem subset : ∀ᶠ R in roomy V C, Z ⊆ R := (roomy_subset S.honest.countable).mono fun _ =>
  (Set.subset_sdiff.2 ⟨le_rfl, S.apart.union_right (S.honest.disjoint.mono_right (Set.iUnion_mono fun _ => le_sup_left))⟩).trans

theorem lies : ∀ᶠ R in roomy V C, (ω.act G).In fun v => On (sitesOf R C v) := by
  filter_upwards [roomy_lies fun m T => S.spare (g m T).2, S.subset] with R using S.honest.lies (in_cls g)

theorem sliced_narrow (l : |θ| ≤ 1 / 2) (p : 0 < (base γ C).mass (obj C G)) (q : 0 < (ω.act G).dg.total)
    (u : (m + 1) * dev (base γ C) θ (obj C G) ≤ (base γ C).mass (obj C G)) (v : V.Countable) : Sliced m γ 0 Z V C P ω G := by
  obtain ⟨A, -, ⟨⟨c, dA⟩, o⟩, z⟩ := Site.exists_large ((roomy_countable.and (roomy_lies (C := C) fun m T => S.spare (g m T).2)).and S.subset)
  dsimp only at c o z dA; generalize A \ _ = A at c o z dA
  have all : ⋃ k, C.sites k ⊆ C.all := Set.iUnion_mono fun _ => le_sup_left
  have c' := (c.union v).union C.countable_all
  obtain ⟨X, x, ox, r⟩ := S.small c' (lt_min (inv_pos.2 q) one_pos) (min_le_right ..)
  obtain ⟨e, i, oe, rfl⟩ := exists_proj c' ox
  obtain ⟨W, w, cw, oe⟩ := On.exists_countable oe
  obtain ⟨N, cn, inf, dn⟩ := exists_infinite_off (c'.union cw)
  have pr : 0 < rk e.range := r ▸ lt_min (inv_pos.2 q) one_pos
  have or := Twigs.range_mem oe
  have g' : (G.cut e.range).In (C.within P) := fun m T => Class.inf _ (g m T) (Class.pow _ ⟨C.cls_of_off (by sites), x⟩)
  have st := (isHeavy_vertex_of_pos (.refl (Coin h n s)) univ univ S.honest.pos).stable
  have k (t) : (base γ C).h t (obj C (G.cut e.range)) = (base γ C).h t (obj C G) * rk e.range := by
    rw [h_at (in_cls g) st, h_at (in_cls g') st, CoinSiteAssignment.rank_cut (stable_on st _) (in_cls g) (by sites) fun m T => by sites [o m T]]
  have mass : (base γ C).mass (obj C (G.cut e.range)) = (base γ C).mass (obj C G) * rk e.range := by
    simp only [mass, k, MeasureTheory.integral_mul_const]; ring
  have E := S.honest.lies (in_cls g) o z
  have sub (v) : ⋃ k ∈ used v, C.sites k ⊆ C.all := (Set.iUnion₂_subset_iUnion ..).trans all
  have E' : (ω.act G).In fun _ => On Wᶜ := fun m v => by sites [show On (A ∪ _) _ from E m v, sub v]
  have total : (ω.act (G.cut e.range)).dg.total = (ω.act G).dg.total * rk e.range := by
    rw [act_cut, total_diagram, total_diagram, sum_mul]; exact sum_congr rfl fun v _ => h_cut (fun m => (On.indep_compl or (E' m v)).symm) 0
  filter_upwards [roomy_countable, roomy_subset (c.union (cw.union cn)), S.lies g] with R ⟨cr, _⟩ big E₁
  obtain ⟨ρ, on, norm, rank⟩ := Dg.exists_scaled (D := (ω.act G).dg) (U := sitesOf R C) (fun v => cr.union (C.countable_all.mono (sub v))) inf
    (fun v => Set.subset_union_of_subset_left (by sites) _) (liesOn_diagram fun m v => On.inter (E₁ m v) (by change On Nᶜ _; sites [show On (A ∪ _) _ from E m v, sub v]))
    (inv_pos.2 q).le (inv_mul_cancel₀ q.ne').le
  refine ⟨1, fun _ => (ω.act G).dg.total, fun _ => ρ, fun _ => q.le, fun _ => ⟨G.cut e.range, θ, N, inf, by sites, by sites, by sites, g',
    fun m T => by dsimp only; sites [o m T], l, mass ▸ mul_pos p pr, ?_, by grw [total, r, min_le_left, mul_inv_cancel₀ q.ne'], on, ?_, fun A a => ?_⟩,
    by simp, fun A a => by simp [rank A a, q.ne']⟩
  · simp only [mass, dev, above, below, k, MeasureTheory.integral_mul_const] at u ⊢; linear_combination rk e.range * u
  · simp only [Rep.total, norm, ← mul_sum]; exact inv_mul_cancel₀ q.ne'
  rw [total, rank A a, act_cut, rank_diagram_cut i oe E' fun _ v => On.mono (a _ v).2 (Set.compl_subset_compl.2 (Set.subset_union_of_subset_left (by sites) _))]
  change _ * rk e.range = _; field

theorem sliced_cone {A : Cx Ω _} {f : A.Hom G} (i : A.In (C.within P)) (x : Sliced m γ a Z V C P ω A) (y : Sliced m γ b Z V C P ω f.cone) :
    Sliced m γ (a + b + ∑ v, (Sample.off (ω.act A) v + Sample.off (ω.act f.cone) v)) Z V C P ω G := by
  filter_upwards [x, y, S.lies i, S.lies g] with R ⟨_, p, ρ, x₁, x₂, x₃, x₄⟩ ⟨_, q, σ, y₁, y₂, y₃, y₄⟩ o o'
  have l := sum_nonneg fun v (_ : v ∈ univ) => (error_le_off ω f v).1
  have u := sum_le_sum fun v (_ : v ∈ univ) => (error_le_off ω f v).2
  rw [sum_sub_distrib, sum_add_distrib] at l u; simp only [← total_diagram] at l u; rw [abs_le] at x₃ y₃
  refine ⟨_, Fin.append p q, Fin.append ρ σ, Fin.addCases (by simpa using! x₁) (by simpa using! y₁), Fin.addCases (by simpa) (by simpa), ?_, fun A c => ?_⟩ <;>
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, abs_le]
  · constructor <;> linarith
  · linarith [x₄ A c, y₄ A c, rank_add_le ω f o o' c]
end Setting

variable (C) in
theorem Slow.exists_sliced (S : Slow γ h s d) : ∃ N > 0, ∀ {m : ℕ} {η Z V P B G b} {ω : Oper Ω B _ _}, Setting γ η Z V C P ω → V.Countable → G.In (C.within P) →
    η ≤ 1 / (m + 1) ^ 3 → (base γ C).above (1 / 2) (obj C G) + (base γ C).below (-(1 / 2)) (obj C G) < 1 / (m + 1) ^ 3 → (base γ C).mass (obj C G) < b →
      (ω.act G).dg.total ≤ N * b ∧ Sliced m γ (2 * N * (1 + b) / (m + 1)) Z V C P ω G := by
  obtain ⟨M, bd⟩ := S.exists_bound C
  have pM := bd.pos
  obtain ⟨N, pN, big⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (Fintype.card (Vertex h n s) * (2 * M)))).exists
  refine ⟨N, pN, fun {m η Z V P B G b ω} H v g small tail mass => ?_⟩
  have pη := H.honest.err_pos
  have total {G : Cx Ω _} (g : G.In (C.within P)) := (H.honest.total_le (H.isIn g) bd (small.trans (div_le_one_of_le₀ (one_le_pow₀ (by simp)) (by positivity)))).trans
    (mul_le_mul_of_nonneg_right big (mass_nonneg ..))
  have one {G : Cx Ω _} (g : G.In (C.within P)) {θ} (l : |θ| ≤ 1 / 2) : Sliced m γ (N * ((m + 1) * dev (base γ C) θ (obj C G))) Z V C P ω G := by
    refine (le_or_gt _ _).elim sliced_total.mono fun u => ?_
    have p : 0 ≤ (m + 1) * dev (base γ C) θ (obj C G) := mul_nonneg (by positivity) (deviation_nonneg₃ ..)
    have k := lt_of_mul_lt_mul_left (u.trans_le (total g)) pN.le
    exact (H.sliced_narrow g l (p.trans_lt k) (lt_of_le_of_lt (by positivity) u) k.le v).mono (by positivity)
  have key {τ : ℝ} (pτ : 0 < τ) (k : ℕ) : ∀ {G : Cx Ω _} {θ a b}, G.In (C.within P) → -(1 / 2) ≤ θ → θ + k * τ = 1 / 2 →
      (base γ C).above (1 / 2) (obj C G) + (base γ C).below θ (obj C G) < a → (base γ C).mass (obj C G) < b →
        Sliced m γ (N * ((m + 1) * (a + τ * b)) + k * (N * (a + η * b))) Z V C P ω G := by
    induction k with
    | zero =>
      intro G θ a b g _ e x y
      obtain rfl : θ = 1 / 2 := by simpa using e
      exact (one g (θ := 1 / 2) (by norm_num)).mono (by
        rw [Nat.cast_zero, zero_mul, add_zero]; gcongr; exact x.le.trans (le_add_of_nonneg_right (mul_nonneg pτ.le ((mass_nonneg ..).trans y.le))))
    | succ k ih =>
      intro G θ a b g l e x y
      obtain ⟨ε, pε, u⟩ := exists_pos_mul_lt (lt_min (sub_pos.2 x) (sub_pos.2 y)) 5
      obtain ⟨x, y⟩ := lt_min_iff.1 u
      obtain ⟨A, f, i, c⟩ := exists_cut H.movable (isHeavy_vertex_of_pos (.refl _) univ univ S.pos) g (θ + τ) pε
      push_cast at e ⊢
      refine (H.sliced_cone g i (one i (θ := θ) (abs_le.2 ⟨l, by linarith [mul_pos (Nat.cast_add_one_pos (α := ℝ) k) pτ]⟩))
        (ih (θ := θ + τ) (a := (base γ C).above (1 / 2) (obj C f.cone) + 2 * ε) (i.cone g f) (by linarith) (by linarith) (by linarith [c.below_le])
          (lt_add_of_pos_right _ pε))).mono ?_
      have c₁ := c.above_add (1 / 2); have c₂ := c.below_add θ; have c₃ := c.mass_add; have c₄ := c.above_le
      have := (base γ C).above_nonneg (1 / 2) (obj C A); have := (base γ C).below_nonneg θ (obj C A); have := (base γ C).below_nonneg θ (obj C f.cone)
      have := (base γ C).mass_nonneg (obj C A); have := (base γ C).mass_nonneg (obj C f.cone)
      have pa : 0 ≤ a := by linarith [(base γ C).above_nonneg (1 / 2) (obj C G), (base γ C).below_nonneg θ (obj C G)]
      have pb : 0 ≤ b := by linarith
      have s : (base γ C).mass (obj C A) + ((base γ C).mass (obj C f.cone) + ε) ≤ b := by linarith
      grw [sum_le_card_nsmul _ _ (2 * M * (a + η * b)) fun v _ => ?_, nsmul_eq_mul, ← mul_assoc (#univ : ℝ), card_univ, big, add_one_mul (k : ℝ), ← add_assoc, ← add_assoc,
        ← mul_add, ← mul_add]
      · gcongr N * (_ * ?_) + _ * (N * (?_ + η * ?_)) + _
        exacts [by rw [dev]; linarith [(base γ C).above_le_add (obj C A) (by linarith : θ ≤ θ + τ), mul_le_mul_of_nonneg_left s pτ.le], by linarith, by linarith]
      grw [H.honest.off_le (H.isIn i) v bd le_rfl l, H.honest.off_le (H.isIn (i.cone g f)) v bd le_rfl l, bd.size (in_cls i), bd.size (in_cls (i.cone g f))]
      linear_combination 2 * M * (c₁ + c₂ + x.le + 3 * pε.le) + η * M * (s + pε.le + pb)
  have pb := (mass_nonneg ..).trans mass.le
  refine ⟨by grw [total g, mass], (key (τ := 1 / (m + 1) ^ 2) (by positivity) ((m + 1) ^ 2) g le_rfl (by push_cast; field) tail mass).mono ?_⟩
  grw [small, ← sub_nonneg]; convert (by positivity : 0 ≤ N * m / (m + 1) ^ 2) using 1; push_cast; field

end SteinbergForms.Descent.Sample
