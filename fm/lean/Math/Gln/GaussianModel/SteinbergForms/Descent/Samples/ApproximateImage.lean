import Gln.GaussianModel.SteinbergForms.Descent.Samples.ExactSequences
import Gln.GaussianModel.SteinbergForms.Descent.Samples.NarrowComplex

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergRankThree.Picard.Slices Triangles Angles Angle Angle.Form Filter Topology Real Finset

section
variable {X : Type 1} [Triangles X] (σ : Angles X) (θ : ℝ) {A E Q : X}

structure Gauge (φ : X → ℝ) : Prop where
  zero : φ Triangles.zero = 0
  shift (E : X) : φ (Triangles.shift E) = φ E
  tri {A E Q : X} : Tri A E Q → φ E ≤ φ A + φ Q

theorem gauge_mass : Gauge σ.mass := ⟨σ.mass_zero, σ.mass_shift, σ.mass_le⟩

def angleDeviation (E : X) : ℝ := ⨆ k : ℤ, σ.h (θ + k * π) E

theorem le_angleDeviation (E : X) (k : ℤ) : σ.h (θ + k * π) E ≤ angleDeviation σ θ E :=
  le_ciSup (f := fun k : ℤ => σ.h (θ + k * π) E) ⟨_, Set.forall_mem_range.2 fun _ => h_le_mass ..⟩ k

theorem gauge_angleDeviation : Gauge (angleDeviation σ θ) := by
  refine ⟨by simp [angleDeviation, Angles.h, σ.χ_zero], fun E => ?_, fun t => ciSup_le fun k => by grw [σ.h_le t, le_angleDeviation, le_angleDeviation]⟩
  exact (Equiv.addRight 1).iSup_congr fun k => by simp [h_shift, add_mul, add_assoc]

theorem wobble_le {η : ℝ} (m : η ∈ Set.Ioc 0 1) : angleDeviation σ θ E ≤ 20 * η * σ.mass E + 2 / η * dev σ θ E := ciSup_le fun k => by
  have p := pi_pos; have q := m.1
  have := mul_nonneg q.le (σ.mass_nonneg E); have := div_nonneg (σ.above_nonneg θ E) q.le; have := div_nonneg (σ.below_nonneg θ E) q.le
  have up {t} (l : θ ≤ t) := abs_le.1 (σ.abs_χ_sub_le_add E (θ := θ) (t := t) m (by linarith))
  have lo {t} (l : t ≤ θ) := abs_le.1 (σ.abs_χ_le_add E (θ := θ) (t := t) m (by linarith))
  rw [Angles.h, dev, div_mul_eq_mul_div, mul_div_assoc, add_div]
  obtain l | rfl | l : k ≤ -2 ∨ k = -1 ∨ 0 ≤ k := by omega
  · rify at l; linarith [lo (t := θ + k * π) (by nlinarith), lo (t := θ + k * π + π) (by nlinarith)]
  · norm_num; linarith [lo (t := θ + -π) (by linarith), lo le_rfl]
  · rify at l; linarith [up (t := θ + k * π) (by nlinarith), up (t := θ + k * π + π) (by nlinarith), σ.lin_add_pi (θ + k * π) E]
end

variable {Ω : Lin} [Tensor Ω]

section
variable {J : Type} [Preorder J] {A E : Cx Ω J}

abbrev coimage (f : A.Hom E) : Dg Ω J :=
  { A.dg with
    bot j := A.cycles 0 j ⊓ (E.bounds 0 j).comap f.mat
    bot_mono _ _ l := inf_le_inf (A.cycles_mono 0 l) (comap_mono _ (E.bounds_mono 0 l))
    bot_le _ := inf_le_left }

theorem quotRank_inf_comap_eq_map (f : A.Hom E) (j) {X} (l : X ≤ A.cycles 0 j) : exc X (A.cycles 0 j ⊓ (E.bounds 0 j).comap f.mat) = exc (X.map f.mat) (E.bounds 0 j) := by
  rw [quotRank_map_eq_comap, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 l]

theorem liesOn_coimage {U : J → Set Site} (f : A.Hom E) (a : A.In fun j => On (U j)) (e : E.In fun j => On (U j)) : (coimage f).LiesOn U :=
  fun j => ⟨a.cycles 0 j, Class.inf _ (a.cycles 0 j) (Class.comap _ (e.bounds 0 j))⟩

variable [Fintype J] [DecidableEq J]

def Lipschitz (U : J →o Set Site) (N : ℝ) (Φ : Dg Ω J → ℝ) : Prop := ∀ ⦃D D' m⦄, Maps D D' U m →
  |Φ D - Φ D'| ≤ N * ∑ j, (exc (D.top j) (D.bot j) + exc (D'.top j) (D'.bot j) - 2 * exc ((D.top j).map m) (D'.bot j))

variable {J' : Type} [Preorder J'] {B : FreeIntComplex} {U : J →o Set Site} {N : ℝ} {Φ : Dg Ω J → ℝ}

theorem Lipschitz.le (H : Lipschitz U N Φ) (p : 0 ≤ N) (T : Oper Ω B J' J) {P : J' → Class Ω} (o : ∀ {G : Cx Ω J'}, G.In P → (T.act G).In fun j => On (U j))
    {A Q A₁ N₁ I₀ : Cx Ω J'} (f : A.Hom Q) (a : A₁.Hom A) (b : N₁.Hom (f.comp a).fibre) (c : I₀.Hom ((f.comp a).ofFibre.comp b).cone)
    (iA : A.In P) (iQ : Q.In P) (i₁ : A₁.In P) (i₂ : N₁.In P) (i₃ : I₀.In P) : Φ (coimage (T.actHom f)) ≤ Φ (T.act c.cone).dg +
      N * ∑ j, ((T.act a.cone).h 0 j + (T.act b.cone).h 0 j + (T.act N₁).h 1 j + ((T.act I₀).h 0 j + (T.act I₀).h 1 j)) := by
  have comp {X Y W : Cx Ω J'} (u : X.Hom Y) (v : Y.Hom W) (S) : Lin.Sub.map (L := Ω) (T.actHom v).mat (.map (T.actHom u).mat S) = .map (T.actHom (v.comp u)).mat S := by
    rw [Lin.Sub.map_map]; congr 1; ext; simp [Oper.actHom]
  generalize hg : f.comp a = g at b c ⊢
  generalize hk : g.ofFibre.comp b = k at c ⊢
  have iI := i₂.cone i₁ k
  have l₁ := liesOn_coimage (T.actHom g) (o i₁) (o iQ)
  have l₂ := liesOn_coimage (T.actHom k.inr) (o i₁) (o iI)
  have ker (j) : (coimage (T.actHom k.inr)).bot j = (((T.act N₁).cycles 0 j).map (T.actHom b).mat).map (T.actHom g.ofFibre).mat ⊔ (T.act A₁).bounds 0 j := by
    rw [comp, hk, ← kernel_inr]; exact inf_eq_right.2 ((kernel_inr ..).trans_le (sup_le (Cx.Hom.map_cycles ..) (Cx.bounds_le ..)))
  have sub (j) : (coimage (T.actHom k.inr)).bot j ≤ (coimage (T.actHom g)).bot j := (ker j).trans_le <|
    sup_le ((Lin.Sub.map_mono _ (Cx.Hom.map_cycles ..)).trans (image_ofFibre ..).le) (Cx.Hom.bounds_le_inf ..)
  have use {D D' m} (f : Maps D D' U m) (x : J → ℝ) (l : ∀ j, exc (D.top j) (D.bot j) + exc (D'.top j) (D'.bot j) - 2 * exc ((D.top j).map m) (D'.bot j) ≤ x j) :=
    abs_le.1 ((H f).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => l j) p))
  have x₁ := use (D := coimage (T.actHom g)) (D' := coimage (T.actHom f)) (m := (T.actHom a).mat) ⟨l₁, liesOn_coimage _ (o iA) (o iQ),
    fun h => (T.actHom a).map_cycles 0 _ ⟨_, h, rfl⟩, fun {j x} h => ⟨(T.actHom a).map_cycles 0 _ ⟨_, h.1, rfl⟩,
      Set.mem_of_eq_of_mem (s := ((T.act Q).bounds 0 j : Set _)) (by simp [Oper.actHom, ← hg] : _ = (T.actHom g).mat.app x) h.2⟩⟩ ((T.act a.cone).h 0) fun j => by
        have : (T.actHom f).rank 0 j ≤ (T.act A).h 0 j - (T.actHom a).rank 0 j + (T.actHom g).rank 0 j := by
          grw [← rank_inr, Cx.Hom.rank, excess_triangle₄ _ ((((T.act a.cone).bounds 0 j).comap (T.actHom a.inr).mat).map (T.actHom f).mat), excess_map_le₃, ← quotRank_map_eq_comap,
            kernel_inr, Lin.Sub.map_sup, comp, hg, Cx.Hom.map_bounds, excess_sup_self₇]; rfl
        rw [quotRank_inf_comap_eq_map (T.actHom g) j le_rfl, quotRank_inf_comap_eq_map (T.actHom f) j le_rfl, quotRank_inf_comap_eq_map (T.actHom f) j ((T.actHom a).map_cycles 0 j), comp, hg]
        change (T.actHom g).rank 0 j + (T.actHom f).rank 0 j - 2 * (T.actHom g).rank 0 j ≤ _
        linarith [rank_inr T a 0 j, (T.actHom a.inr).rank_le_target 0 j]
  have x₂ := use (D := coimage (T.actHom k.inr)) (D' := coimage (T.actHom g)) (m := 1) ⟨l₂, l₁, fun h => by rwa [Mat.one_app],
    fun h => by rw [Mat.one_app]; exact sub _ h⟩ ((T.act b.cone).h 0) fun j => by
      have : exc ((coimage (T.actHom g)).bot j) ((coimage (T.actHom k.inr)).bot j) ≤ (T.act b.cone).h 0 j := by
        grw [← (T.actHom b.inr).rank_le_target, Cx.Hom.rank, quotRank_map_eq_comap (T.actHom b.inr).mat, ← excess_map_le₃ (T.actHom g.ofFibre).mat, image_ofFibre, kernel_inr T b, ker,
          Lin.Sub.map_sup, Cx.Hom.map_bounds]
      rw [excess_of_ge₂ (sub j)] at this
      rw [Lin.Sub.map_one, excess_of_ge₂ (Dg.bot_le _ j), excess_of_ge₂ ((coimage (T.actHom g)).bot_le j)]; linarith
  have x₃ := use (D := coimage (T.actHom k.inr)) (D' := (T.act k.cone).dg) (m := (T.actHom k.inr).mat)
    ⟨l₂, liesOn_diagram (o iI), fun h => (T.actHom k.inr).map_cycles 0 _ ⟨_, h, rfl⟩, fun h => h.2⟩ ((T.act N₁).h 1) fun j => by
      rw [quotRank_inf_comap_eq_map (T.actHom k.inr) j le_rfl]; change (T.actHom k.inr).rank 0 j + (T.act k.cone).h 0 j - 2 * (T.actHom k.inr).rank 0 j ≤ _
      rw [rank_inr, h_act_cone, zero_add]; linarith [(T.actHom k).rank_nonneg 1 j]
  have x₄ := use (maps_hom (T.actHom c.inr) (o iI) (o (i₃.cone iI c))) (fun j => (T.act I₀).h 0 j + (T.act I₀).h 1 j) fun j => by
    change (T.act k.cone).h 0 j + (T.act c.cone).h 0 j - 2 * (T.actHom c.inr).rank 0 j ≤ _
    rw [rank_inr, h_act_cone T c, zero_add]; linarith [(T.actHom c).rank_nonneg 1 j, (T.actHom c).rank_le_source 0 j]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]; linarith [x₁.1, x₂.1, x₃.2, x₄.2]
end

variable [Complete Ω] [IsRich Ω] {h n s d : ℕ} {γ θ N : ℝ} {C : CoinSiteAssignment Ω (Coin h n s)} {P : Class Ω} {ν : Type*} {l : Filter ν} {c η : ν → ℝ} {Z : ν → Set Site}
  {B : ν → FreeIntComplex} {ω : ∀ x, Oper Ω (B x) (Finset (Coin h n s)) (Vertex h n s)} {A E : ν → Cx Ω (Finset (Coin h n s))}

variable (γ θ C P l c E) in
structure IsReal : Prop where
  isIn (x) : (E x).In (C.within P)
  bdd : Bdd l c fun x => (base γ C).mass (obj C (E x))
  nil : Nil l c fun x => angleDeviation (base γ C) θ (obj C (E x))

theorem Gauge.cone {I : Type} [DecidableEq I] {C : CoinSiteAssignment Ω I} {φ} (g : Gauge φ) {A E : Cx Ω _} (f : A.Hom E) (a : A.In (C.within P)) (e : E.In (C.within P)) :
    φ (cl (C.within ⊤) f.cone) ≤ φ (cl _ E) + φ (cl _ A) := g.shift (cl _ A) ▸ g.tri (f.tri (in_top (in_cls a)) (in_top (in_cls e))).next

theorem Gauge.unshift {I : Type} [DecidableEq I] {C : CoinSiteAssignment Ω I} {φ} (g : Gauge φ) {E : Cx Ω _} (e : E.In (C.within P)) :
    φ (cl (C.within ⊤) (E.shift (-1))) = φ (cl _ E) := by rw [← unshift_cl (in_top (in_cls e)), ← g.shift, Equiv.apply_symm_apply]

namespace IsReal
variable (R : IsReal γ θ C P l c E)
include R

theorem cone (S : IsReal γ θ C P l c A) (f : ∀ x, (A x).Hom (E x)) : IsReal γ θ C P l c fun x => (f x).cone :=
  ⟨fun x => (S.isIn x).cone (R.isIn x) _, (R.bdd.add S.bdd).mono fun x => (gauge_mass _).cone _ (S.isIn x) (R.isIn x),
    (R.nil.add S.nil).mono fun x => (gauge_angleDeviation ..).cone _ (S.isIn x) (R.isIn x)⟩

theorem unshift : IsReal γ θ C P l c fun x => (E x).shift (-1) :=
  ⟨fun x => (R.isIn x).shift _, R.bdd.mono fun x => ((gauge_mass _).unshift (R.isIn x)).le, R.nil.mono fun x => ((gauge_angleDeviation ..).unshift (R.isIn x)).le⟩

theorem cut (p : 0 < γ) (mv : ∀ k, Movable (C.sites k) P) {e : ν → ℝ} (pe : ∀ x, 0 < e x) (z : Nil l c e) (k : ℤ) :
    ∃ (A : ν → Cx Ω _) (f : ∀ x, (A x).Hom (E x)), IsReal γ θ C P l c A ∧ (Nil l c fun x => (base γ C).above (θ + k * π) (obj C (A x))) ∧
      Nil l c fun x => (base γ C).below (θ + k * π + π) (obj C (f x).cone) := by
  choose A f a cut using fun x => exists_cut mv (isHeavy_vertex_of_pos (.refl _) univ univ p) (R.isIn x) (θ + k * π + π / 2) (pe x)
  have S : IsReal γ θ C P l c A := ⟨a, (R.bdd.add z.bdd).mono fun x => by linarith [(cut x).mass_add, (base γ C).mass_nonneg (obj C (f x).cone)],
    (R.nil.add (z.add z)).mono fun x => ciSup_le fun m => by
      have := (base γ C).h_nonneg (θ + m * π) (obj C (f x).cone)
      grw [← le_angleDeviation _ _ _ m]; simp only [Angles.h] at this ⊢; linarith [(cut x).χ_add (θ + m * π), (cut x).χ_add (θ + m * π + π)]⟩
  obtain ⟨M, pM, cross⟩ := exists_cross pi_div_two_pos.le (half_lt_self pi_pos)
  refine ⟨A, f, S, ((z.add S.nil).mul pM.le).mono fun x => ?_, ((z.add (R.cone S f).nil).mul pM.le).mono fun x => ?_⟩
  · grw [(cross _ _ _).1, (cut x).above_le, le_angleDeviation]
  · grw [(cross _ _ _).2, add_sub_assoc, sub_half, add_sub_cancel_right, (cut x).below_le, le_angleDeviation]
end IsReal

theorem nil_coimage (S : Slow γ h s d) (mv : ∀ k, Movable (C.sites k) P) (H : ∀ x, CubeSample γ (η x) (Z x) C (ω x)) (z : ∀ x, P ≤ On (Z x)ᶜ) (t : Tendsto η l (𝓝 0))
    (pc : ∀ x, 0 < c x) (small : |θ| ≤ 1 / 2) {U Φ} (st : Lipschitz U N Φ) (pN : 0 ≤ N) (o : ∀ x {G : Cx Ω _}, G.In (C.within P) → ((ω x).act G).In fun j => On (U j))
    (key : ∃ M ≥ 0, ∀ x {G : Cx Ω _}, G.In (C.within P) → Φ ((ω x).act G).dg ≤ M * (dev (base γ C) θ (obj C G) + η x * C.size G))
    (a : IsReal γ θ C P l c A) (e : IsReal γ θ C P l c E) (f : ∀ x, (A x).Hom (E x)) : Nil l c fun x => Φ (coimage ((ω x).actHom (f x))) := by
  obtain ⟨M, b⟩ := S.exists_bound C
  obtain ⟨_, _⟩ := abs_le.1 small
  have p := pi_gt_three
  have cut {E} (R : IsReal γ θ C P l c E) := R.cut S.pos mv (fun x => mul_pos (H x).err_pos (pc x)) (Bdd.self.small (fun x => (pc x).le) t)
  have size {E} (R : IsReal γ θ C P l c E) : Nil l c fun x => η x * C.size (E x) :=
    ((R.bdd.mul b.pos.le).mono fun x => b.size (in_cls (R.isIn x))).small (fun _ => C.size_nonneg _) t
  have i {E} (R : IsReal γ θ C P l c E) (x) : (E x).In (C.within (On (Z x)ᶜ)) := fun m T => ⟨(R.isIn x m T).1, z x (R.isIn x m T).2⟩
  have up {E t} (R : IsReal γ θ C P l c E) (u : Nil l c fun x => (base γ C).above t (obj C (E x))) (m : ℤ) (k : t + 1 ≤ m * π - π / 2) (v) :=
    (((u.mul b.pos.le).mul zero_le_two).add (size R)).mono fun x => (H x).h_le_above (i R x) v b k
  have lo {E} (R : IsReal γ θ C P l c E) (u : Nil l c fun x => (base γ C).below (θ + (0 : ℤ) * π + π) (obj C (E x))) (v) :=
    (((u.mul b.pos.le).mul zero_le_two).add (size R)).mono fun x => (H x).h_le_below (m := 0) (i R x) v b (by push_cast; linarith)
  obtain ⟨A₁, f₁, R₁, u₁, l₁⟩ := cut a 0
  have RN := (e.cone R₁ fun x => (f x).comp (f₁ x)).unshift
  obtain ⟨N₁, f₂, R₂, u₂, l₂⟩ := cut RN 0
  have RI := R₁.cone R₂ fun x => ((f x).comp (f₁ x)).ofFibre.comp (f₂ x)
  obtain ⟨I₀, f₃, R₃, u₃, l₃⟩ := cut RI (-1)
  obtain ⟨K, pK, key⟩ := key
  refine Nil.mono (.add (((((u₁.add u₂).add u₃).add l₃).add (size (RI.cone R₃ f₃))).mul pK |>.mono fun x => (key x ((RI.cone R₃ f₃).isIn x)).trans ?_)
    ((Nil.sum fun v _ => (((lo (a.cone R₁ f₁) l₁ v).add (lo (RN.cone R₂ f₂) l₂ v)).add (up R₂ u₂ 1 (by push_cast; linarith) v)).add
      ((up R₃ u₃ 0 (by push_cast; linarith) v).add (up R₃ u₃ 1 (by push_cast; linarith) v))).mul pN))
    fun x => st.le pN (ω x) (o x) (f x) (f₁ x) (f₂ x) (f₃ x) (a.isIn x) (e.isIn x) (R₁.isIn x) (R₂.isIn x) (R₃.isIn x)
  have cone {A E : Cx Ω _} (g : A.Hom E) (a : A.In (C.within P)) (e : E.In (C.within P)) (t) (u : t ≤ θ + π) :
      (base γ C).above θ (obj C g.cone) ≤ (base γ C).above θ (obj C E) + (base γ C).above t (obj C A) := by
    grw [above_le _ (tri_obj g (in_cls a) (in_cls e)).next, above_shift]; gcongr; exact above_anti _ _ u
  gcongr K * (?_ + _)
  grw [dev, cone _ (R₃.isIn x) (RI.isIn x) (θ + (-1 : ℤ) * π) (by push_cast; linarith), cone _ (R₂.isIn x) (R₁.isIn x) θ (by linarith)]
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_neg, Int.cast_one, neg_one_mul, neg_add_cancel_right, le_rfl]

end SteinbergForms.Descent.Sample
