import Gln.GaussianModel.SteinbergForms.Crossing.Depth.ModuleNumbers
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.CrossingNumber

noncomputable section
namespace SteinbergForms.Lifting
open GaussianFoundations CategoryTheory Limits Degrees Filter Topology Finset Nets RamanujanBound

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n W : ℕ} [NeZero n] (k : ℕ) [NeZero k]
set_option linter.unusedSectionVars false

theorem Exp.deg_nsmul (e : Exp n) : (k • e).deg = k • e.deg := by ext; simp [Exp.deg, mul_sum]

theorem Exp.order_nsmul {ι : Type} (P : ι → Exp n) : Exp.order (k • P ·) = k • Exp.order P := by
  funext v; simp [Exp.order, NNReal.mul_iInf, mul_sum, mul_add, mul_assoc]

abbrev Scheme.scale (Y : Scheme n) : Scheme n where
  B := Y.B
  form w φ := Y.form (k • w) (k • φ)
  form_anti _ _ _ l := Y.form_anti _ (nsmul_le_nsmul_right l k)
  mul_mem a b := by simpa only [smul_add] using Y.mul_mem a b
  mono e := Y.mono (k • e)
  mono_zero := by rw [smul_zero, Y.mono_zero]
  mono_add _ _ := by rw [smul_add, Y.mono_add]
  mono_comm _ := Y.mono_comm _
  mono_mem e := by simpa only [Exp.deg_nsmul, Exp.order_nsmul] using Y.mono_mem (k • e)
  generates P Q d w a b s m := by
    simp only [smul_add k, smul_comm k (_ + _ : ℕ), ← Exp.order_nsmul k] at m ⊢
    exact Y.generates _ _ (fun j => by rw [Exp.deg_nsmul, a]) (fun j i => by rw [Exp.deg_nsmul]; exact nsmul_lt_nsmul_right (NeZero.ne k) (b j i)) s m

abbrev Scheme.Cut.scale {Y : Scheme n} {q} (γ : Y.Cut q) : (Y.scale k).Cut q where
  ϖ := γ.ϖ
  ϖ_mem := by simpa only [Scheme.sec, smul_zero] using γ.ϖ_mem
  ϖ_comm := γ.ϖ_comm
  ideal p t w := γ.ideal p t (k • w)
  ideal_zero _ _ := by simp only [γ.ideal_zero, Scheme.sec, smul_zero]
  ideal_anti _ _ := γ.ideal_anti _ _
  mul_mem a b := by simpa only [smul_add] using γ.mul_mem a b
  cover a b := by simpa only [smul_add, Scheme.sec, smul_zero] using γ.cover a b
  incidence := γ.incidence.imp fun N h ε p => by
    obtain ⟨δ, p, l, h⟩ := h ε p
    obtain ⟨δ, rfl⟩ : ∃ x, k * x = δ := ⟨δ / k, mul_div_cancel₀ _ (NeZero.ne _)⟩
    have le : δ ≤ k * δ := le_mul_of_one_le_left' (Nat.one_le_cast.2 NeZero.one_le)
    have e (c : ℚ≥0) (x : Exp n) : k • c • x = (k * c) • x := by funext _ _; simp [mul_assoc]
    have f (c : ℚ≥0) (x : Lifting.Weight) : k • c • x = (k * c) • x := by funext _; simp [mul_assoc]
    refine ⟨δ, pos_of_mul_pos_right p zero_le, le.trans_lt l, fun i => (h i).imp fun c m => ?_⟩
    simp only [← Exp.order_nsmul k, e, f, mul_left_comm (k : ℚ≥0)]
    refine ⟨m.1, SetLike.le_def.1 (iSup_mono fun p => ?_) m.2⟩
    exact γ.ideal_anti p _ (mul_le_mul_right le _)

theorem Scheme.sec_scale (Y : Scheme n) (a) : (Y.scale k).nets.sec a = Y.nets.sec (k • a) := by simp only [Scheme.sec, smul_zero, map_nsmul]

theorem Scheme.x_scale (Y : Scheme n) (l i) : (Y.scale k).nets.x l i = Y.nets.x l i ^ k := by
  have (k : ℕ) (e) : Y.mono (k • e) = Y.mono e ^ k := by induction k <;> simp only [zero_smul, succ_nsmul, pow_zero, pow_succ, Y.mono_zero, Y.mono_add, *]
  exact this ..

theorem Nets.isNet_pow (A : Nets κ n) (l : κ) : A.grid.IsNet k (fun j => k • Pi.single l j) fun i => A.x l i ^ k := by
  have mem {a b} (e) (h : a + Grid.deg e = b) : A.grid.mono e ∈ A.degrees.hom a b := h ▸ A.grid.mono_mem a e
  refine ⟨⟨fun i _ => A.grid.mono_single l i k ▸ mem _ (by ext; simp [Pi.single_apply]; grind), fun _ _ => (A.x_comm ..).pow_left _⟩, fun i =>
    ⟨Pi.single (i l) (A.grid.mono (Function.update (fun c => Pi.single (i c) k) l 0)), ?_, fun _ _ => ((A.x_comm ..).pow_left _).symm, fun c j _ => ?_⟩⟩
  · simp only [Pi.single_apply (i l), mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [← A.grid.mono_single, ← Grid.mono_add, Grid.pure]; congr 1; funext c; by_cases h : c = l <;> simp [h]
  rw [Pi.single_apply]; split; swap; exact zero_mem _
  exact mem _ (funext fun c => by by_cases h : c = l <;> simp [Grid.deg_apply, h, mul_add])

theorem Nets.exists_piHom {A' A : ι → Nets κ n} (φ : ∀ i, (A' i).B →ₐ[ℚ] (A i).B) (mem : ∀ i a, ∀ s ∈ (A' i).sec a, φ i s ∈ (A i).sec (k • a))
    (x : ∀ i l j, φ i ((A' i).x l j) = (A i).x l j ^ k) : ∃ f : (Nets.pi A').Hom (Nets.pi A) (k • .id _) k, ∀ s, f.φ (pi.pure A' s) = pi.pure A fun i => φ i (s i) := by
  let f := pi.lift (fun i => (pi.single A i).comp (φ i)) fun _ _ h _ _ => pi.single_comm h _ _
  have one (i s) : f (pi.single A' i s) = pi.single A i (φ i s) := pi.lift_single ..
  have e (s) : f (pi.pure A' s) = pi.pure A fun i => φ i (s i) := by
    rw [← noncommProd_mulSingle s]
    refine noncommProd_induction _ _ _ (fun s => f (pi.pure A' s) = pi.pure A fun i => φ i (s i)) (fun s t a b => ?_) (by simp [← Pi.one_def]) fun i _ => ?_
    · rw [map_mul, map_mul, a, b, ← map_mul]; simp [Pi.mul_def]
    rw [← pi.single_eq, one, pi.single_eq]; exact congrArg _ (funext fun j => (Pi.apply_mulSingle (fun i => ⇑(φ i)) (fun _ => map_one _) ..).symm)
  refine ⟨⟨f, fun {a s} h => ?_, fun l => ?_⟩, e⟩
  · rw [pi.sec_eq] at h
    exact (Submodule.span_le (p := ((Nets.pi A).sec (k • a)).comap f.toLinearMap)).2 (by
      rintro _ ⟨s, m, rfl⟩; exact (congrArg (· ∈ _) (e s)).mpr (pi.pure_mem fun i => mem i _ _ (m i))) h
  convert! (Nets.pi A).isNet_pow k l with j
  rw [pi.x_eq, pi.x_eq, ← map_pow, ← x]; exact one ..

variable {Y : ι → Scheme n}

def Scheme.scaleNetsHom (Y : Scheme n) : (Y.scale k).nets.B →ₐ[ℚ] Y.nets.B := .id ℚ Y.B

theorem Scheme.exists_prodHom (Y : ι → Scheme n) : ∃ f : (Scheme.prod fun i => (Y i).scale k).Hom (Scheme.prod Y) (k • .id _) k,
    ∀ s, f.φ (pi.pure (fun i => ((Y i).scale k).nets) s) = pi.pure (Y · |>.nets) fun i => (Y i).scaleNetsHom k (s i) :=
  exists_piHom k _ (fun i a _ h => ((Y i).sec_scale k a).le h) fun i => (Y i).x_scale k

def Scheme.prodHom (Y : ι → Scheme n) := (exists_prodHom k Y).choose

theorem Scheme.prodHom_pure (s) : (prodHom k Y).φ (pi.pure (fun i => ((Y i).scale k).nets) s) = pi.pure (Y · |>.nets) fun i => (Y i).scaleNetsHom k (s i) := (exists_prodHom k Y).choose_spec s

theorem Scheme.prodHom_single (i s) : (prodHom k Y).φ (pi.single (fun i => ((Y i).scale k).nets) i s) = pi.single (Y · |>.nets) i ((Y i).scaleNetsHom k s) := by
  rw [pi.single_eq, prodHom_pure, pi.single_eq]
  exact congrArg _ (funext (Pi.apply_mulSingle (fun i => ⇑((Y i).scaleNetsHom k)) (fun _ => map_one _) i s))

theorem Scheme.prodHom_ϖ {q : ι → ℕ} (γ : ∀ i, (Y i).Cut (q i)) (i) : (prodHom k Y).φ (parts (fun i => (γ i).scale k) i).ϖ = (parts γ i).ϖ := by
  rw [pi.parts_ϖ, pi.parts_ϖ, prodHom_single]; exact congrArg _ rfl

theorem Scheme.prodHom_keeps {q : ι → ℕ} (γ : ∀ i, (Y i).Cut (q i)) (i) : (prodHom k Y).Keeps (parts (fun i => (γ i).scale k) i) (parts γ i) :=
  ⟨⟨1, 1, (prod Y).one_mem, by rw [pow_one, mul_one, prodHom_ϖ]⟩, fun {p a _} h =>
    pi.ideal_le (V := ((parts γ i).ideal p (k • a)).comap (prodHom k Y).φ.toRatAlgHom.toLinearMap) (fun b c e s m t o => by
      change (prodHom k Y).φ (_ * t) ∈ (parts γ i).ideal p (k • a)
      rw [map_mul, prodHom_single, ← e, smul_add, ← map_nsmul]
      exact ((parts γ i).isIdeal p).mul_right (pi.single_ideal ((congrArg (s ∈ (γ i).ideal p 1 ·) (map_nsmul weight k b)).mpr m)) ((prodHom k Y).mem o)) h⟩

theorem Nets.Functional.exists_ratio {A : Nets κ n} {S : ι → A.Parts} {ν μ V} (F : Functional S ν W) (G : Functional S μ V) (c : ℕ)
    (h : ∀ s, ∃ p ∈ Crossing.Diagonal.small n κ, ∀ f, μ s f - c * ν s f = Crossing.Diagonal.shift κ p f 0) :
    ∃ U : ℕ, ∀ {C : Type 1} [Category.{0} C] [Abelian C] [SemiLength C] {N : A.Mod C}, Tors S N → |G N.ranks - c * F N.ranks| ≤ U * A.defect U N := by
  choose p m e using h
  choose T t using fun s => Crossing.Diagonal.exists_small (m s)
  let U := c * W + W + V + ∑ s, T s
  have mul {x y : ℝ} (h : |x| ≤ y) : |c * x| ≤ c * y := by grw [abs_mul, h, Nat.abs_cast]
  let H : Functional S μ (2 * U + U) := ⟨(c * F ·), fun _ _ => by rw [F.smul, mul_left_comm], fun C =>
    ⟨⟨fun t => (mul ((F.valid' C).abs_le t)).trans (mul_size_le (by omega) _), fun t e => by
      simp only [← mul_sub]; grw [mul ((F.valid' C).ext t e), mul_add, mul_add, mul_add]
      exact add_le_add (mul_defect_le (by omega) _) (mul_defect_le (by omega) _)⟩, fun {N s} a b => by
      have x := (mul ((F.valid' C).side a b)).trans (mul_defect_le (W := U) (by omega) _)
      have y := (t s A C N).trans (defect_le (W := U) (le_add_left (single_le_sum (f := T) (by simp) (mem_univ s))) _)
      grw [← mul_defect_le le_rfl]; rw [← e, abs_le] at y; rw [abs_le] at x ⊢; constructor <;> push_cast at x y ⊢ <;> linarith⟩⟩
  exact (Functional.unique ι κ n (2 * U + U)).imp fun _ u _ _ _ _ _ => u (G.mono (by omega)) H

section
open RankTwoForms RankTwoForms.ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {A A' : Nets κ n} {S : ι → A.Parts} {S' : ι → A'.Parts} {d : (κ → ℕ) →+ κ → ℕ} {m : ℕ}

theorem Nets.Hom.mem_hom' (f : A'.Hom A d m) {a b s} (h : s ∈ A'.hom a b) : f.φ s ∈ A.hom (d a) (d b) := by simpa using f.mem_hom 0 h

abbrev Piece.res (M : Piece K S) (f : A'.Hom A d m) (e : ∀ i, f.φ (S' i).ϖ = (S i).ϖ) : Piece K S' :=
  @Piece.mk _ _ _ _ _ _ _ _ _ (M.σ <| d ·) _ ⟨fun _ _ s => M.R.act _ _ (f.φ s), fun h k => map_add f.φ .. ▸ M.R.act_add (f.mem_hom' h) (f.mem_hom' k),
    fun h k => map_mul f.φ .. ▸ M.R.act_mul (f.mem_hom' h) (f.mem_hom' k)⟩ (M.V <| d ·)
    ⟨⟨fun i => (M.adic.small i).imp fun _ h => ⟨h.1, fun a => by simpa only [e, map_one] using h.2 (d a)⟩⟩, fun h => M.adic.integral (f.mem_hom' h)⟩
    ⟨fun h => M.stable.mem (f.mem_hom' h), fun h => by simpa only [map_one] using M.stable.one h⟩

theorem Piece.tendsto_defect (M : Piece K S) (r : ∀ W, M.defect W = 0) (W : ℕ) : Tendsto (fun θ => W * (A.defect W (M.lattice.cut θ).mod / θ)) atTop (𝓝 0) := by
  simpa [show A.defect W M.stable.mod = 0 from r W] using (M.lattice.tends.defect W).const_mul (W : ℝ)

theorem Piece.tendsto_number (M : Piece K S) (r : ∀ W, M.defect W = 0) {ν} {F : Functional S ν W} (long : F.IsLong) :
    Tendsto (fun θ => F (M.lattice.cut θ).mod.ranks / θ) atTop (𝓝 (M.number F)) := tendsto_sub_nhds_zero_iff.1 <|
  squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun _ p => (abs_sub_comm ..).trans_le (M.abs_number_sub_le long p)) (M.tendsto_defect r W)

theorem Piece.ranks_res (M : Piece K S) (f : A'.Hom A d m) (e : ∀ i, f.φ (S' i).ϖ = (S i).ϖ) :
    (M.res f e).stable.mod.ranks = M.stable.mod.ranks ∘ f.block ∧ ∀ θ, ((M.res f e).lattice.cut θ).mod.ranks = (M.lattice.cut θ).mod.ranks ∘ f.block := by
  have : f.block = fun m => ⟨(d <| m.src ·), (d <| m.tgt ·), (f.φ <| m.entry · ·), fun i j => f.mem_hom' (m.mem i j)⟩ := by
    funext; simp only [Nets.Hom.block, zero_add]
  simp only [this, Rep.Pair.ranks_mod]; exact ⟨rfl, fun _ => rfl⟩

theorem Piece.defect_res (M : Piece K S) (f : A'.Hom A d m) (e : ∀ i, f.φ (S' i).ϖ = (S i).ϖ) (r : ∀ W, M.defect W = 0) (W) : (M.res f e).defect W = 0 := by
  rw [defect, defect_of_ranks (c := 1) (N := (f.res 0).obj M.stable.mod) ((M.ranks_res f e).1.trans (one_smul ..).symm), one_mul]
  have h : Nets.Regular (A := fun _ => A) (fun _ => 1) fun _ => M.stable.mod := fun a k => by
    obtain ⟨W, m⟩ := exists_window a
    simp only [((A.homology_le_defect M.stable.mod m k).trans (r W).le).antisymm (Mod.homology_nonneg _ (A.isChain a k))]; exact Tiny.zero
  exact sum_eq_zero fun a _ => sum_eq_zero fun k _ => Asymptotics.isLittleO_const_const_iff.1 (h.res (fun _ => f) 0 a k)

abbrev Piece.scale {q : ι → ℕ} {γ : ∀ i, (Y i).Cut (q i)} (M : Piece K (Scheme.parts γ)) : Piece K (Scheme.parts fun i => (γ i).scale k) :=
  M.res (Scheme.prodHom k Y) (Scheme.prodHom_ϖ k γ)

theorem Piece.number_scale {Y : Bool → Scheme n} {q : Bool → ℕ} [∀ i, NeZero (q i)] {γ : ∀ i, (Y i).Cut (q i)} (M : Piece K (Scheme.parts γ)) (r : ∀ W, M.defect W = 0) :
    (M.scale k).number (Scheme.number _) = k ^ (2 * (n - 1)) * M.number (Scheme.number γ) := by
  obtain ⟨V, h⟩ := Functional.comap Bool (Bool × Fin 2) n (Scheme.bound n q) Bool (Bool × Fin 2) n k (k • .id _)
  obtain ⟨G, -, e⟩ := h (Scheme.number fun i => (γ i).scale k) (Scheme.prodHom k Y) id (Scheme.prodHom_keeps k γ)
  obtain ⟨U, u⟩ := (Scheme.number γ).exists_ratio G (k ^ (2 * (n - 1))) fun s => by rw [Nat.cast_pow]; exact Crossing.Diagonal.exists_scaled q k s
  refine sub_eq_zero.1 (tendsto_nhds_unique (((M.scale k).tendsto_number (M.defect_res _ _ r) (Scheme.isLong_number _)).sub
    ((M.tendsto_number r (Scheme.isLong_number γ)).const_mul _)) (squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun θ p => ?_) (M.tendsto_defect r U)))
  rw [(M.ranks_res ..).2, ← e, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, norm_div, Real.norm_of_nonneg p.le, ← Nat.cast_pow]
  exact div_le_div_of_nonneg_right (u (M.adic.tors fun _ => le_rfl)) p.le

end

variable (ι κ n W) in
theorem Nets.Functional.exists_split : ∃ V : ℕ, ∃ c > 0, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} (F : Functional S ν W) {C : Type 1} [Category.{0} C] [Abelian C] [SemiLength C]
    {N N' : A.Mod C} (E : (ι → Bool) → (N ⟶ N')) (δ : ℝ), Tors S N → (∀ p i a b, ∀ s ∈ (S i).ideal (p i) b, (E p).app a ≫ N'.act a (a + b) s = 0) →
    (∀ a ∈ window κ (V + n), len (N.obj a) ≤ rank ((∑ p, E p).app a) + δ ∧ ∑ p, rank ((E p).app a) ≤ len (N.obj a) + δ) →
    (∀ a ∈ window κ V, ∀ k, N.homology (fun j => a + Pi.single k j) (A.x k) ≤ δ) → |F N.ranks - ∑ p, ν p fun a => rank ((E p).app a)| ≤ c * δ := by
  obtain ⟨V, near⟩ := Functional.nearIso.{1} ι κ n W
  let r : ℝ := Fintype.card (ι → Bool)
  let b : ℝ := #(window κ (V + W)) * (Fintype.card κ * (1 + 3 * 2 ^ n))
  refine ⟨V + W, V * (r * b + #(window κ V) * 3) + (r + 1) * W * (r * b) + 1, by positivity, fun {A S ν} F C _ _ _ N N' E δ t kill size reg => ?_⟩
  have pos : 0 ≤ δ := by
    obtain ⟨x, y⟩ := size 0 (by simp); rw [Mod.sum_app] at x; linarith [rank_sum_le univ (E · |>.app 0)]
  choose I π m e _ _ using fun p => (⟨_, _, _, Abelian.image.fac (E p), inferInstance, inferInstance⟩ : ∃ (I : _) (π : N ⟶ I) (m : _), π ≫ m = E p ∧ Epi π ∧ Mono m)
  have l (p a) : rank ((E p).app a) = len ((I p).obj a) := rank_eq_len ((π p).app a) ((m p).app a) congr(($(e p)).app a)
  have defect (p) {U} (u : U ≤ V + W) : A.defect U (I p) ≤ b * δ := by
    refine (A.defect_mono _ u).trans ((sum_le_sum fun a h => sum_le_sum (g := fun _ => δ + 3 * 2 ^ n * δ) fun k _ => ?_).trans_eq (by simp [b]; ring))
    have c := A.isChain a k
    let P {M M' : A.Mod C} (u : M ⟶ M') := biproduct.map fun s : Finset (Fin n) => u.app (a + Pi.single k #s)
    have size (s : Finset (Fin n)) := size (a + Pi.single k #s) (mem_window.2 fun i => add_le_add (mem_window.1 h i) (by
      rw [Pi.single_apply]; split; exacts [by simpa using s.card_le_univ, n.zero_le]))
    have x := rank_sylvester (N.koszul (a + Pi.single k ·) (A.x k)) (P (∑ p, E p))
    have y : rank (N.koszul (a + Pi.single k ·) (A.x k) ≫ P (∑ p, E p)) ≤ ∑ p, rank ((I p).koszul (a + Pi.single k ·) (A.x k)) := by
      rw [show P (∑ p, E p) = ∑ p, P (π p) ≫ P (m p) from biproduct.hom_ext _ _ (by simp [P, ← e, Preadditive.sum_comp, Preadditive.comp_sum]), Preadditive.comp_sum]
      exact (rank_sum_le ..).trans (sum_le_sum fun p _ => by rw [← Category.assoc, Mod.koszul_comm c, Category.assoc]; exact rank_comp_comp_le ..)
    have u := sum_le_sum (s := univ) fun s _ => (size s).1
    have v := sum_le_sum (s := univ) fun s _ => (size s).2
    have w := single_le_sum (fun p _ => (I p).homology_nonneg c) (mem_univ p)
    have z := reg a h k
    rw [sum_comm] at v
    simp only [P, rank_biproduct_map, len_biproduct, Mod.homology, sum_sub_distrib, sum_add_distrib, ← mul_sum, l, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at x y u v w z ⊢
    linarith
  have sum (s : Finset (ι → Bool)) : ∃ (J : A.Mod C) (u : N ⟶ J) (v : _), u ≫ v = ∑ p ∈ s, E p ∧ Tors S J ∧ (∀ a, len (J.obj a) = ∑ p ∈ s, len ((I p).obj a)) ∧
      (∀ U ≤ V + W, A.defect U J ≤ #s * (b * δ)) ∧ |F J.ranks - ∑ p ∈ s, ν p fun a => len ((I p).obj a)| ≤ #s * ((r + 1) * W * (b * δ)) := by
    induction s using cons_induction with
    | empty =>
      obtain ⟨J, z, t⟩ := (Tors (C := C) S).exists_prop_of_containsZero
      have l a := len_of_isZero (Mod.isZero_iff.1 z a)
      exact ⟨J, 0, 0, by simp, t, l, fun U _ => by simpa [Nets.size, l] using A.defect_le_size U J, by simpa [Nets.size, l] using F.valid.abs_le t⟩
    | cons p s h ih =>
      obtain ⟨J, u, v, q, tors, len, reg, num⟩ := ih
      have short : Mod.IsShort (biprod.inl : I p ⟶ I p ⊞ J) biprod.snd := Mod.isShort_of (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact
      have t' := (Tors S).prop_X₂_of_shortExact short.shortExact (t.quot (π p)) tors
      refine ⟨_, biprod.lift (π p) u, biprod.desc (m p) v, by rw [biprod.lift_desc, e, q, sum_cons], t', fun a => by rw [short.len_eq, len, sum_cons],
        fun U k => by grw [(A.defect_short U short).2.1, defect p k, reg U k, card_cons]; simp [add_mul, add_comm], ?_⟩
      have x := F.valid.ext t' short.ext
      have y := F.valid.side (p := p) (t.quot (π p)) fun i a c s k => by
        rw [← cancel_mono ((m p).app _), (m p).comm (Forms.mem_hom (((S i).isIdeal _).le _ k)), ← cancel_epi ((π p).app a)]
        simpa [← e] using kill p i a c s k
      grw [defect p le_add_self] at x y; grw [reg W le_add_self] at x
      have z := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (cons p s h).card_le_univ : _ ≤ r) (show 0 ≤ W * (b * δ) by positivity)
      rw [card_cons, Nat.cast_succ] at z ⊢; rw [sum_cons]; rw [abs_le] at x y num ⊢; constructor <;> linarith
  obtain ⟨J, u, v, q, tors, len, reg, num⟩ := sum univ
  have x := near F u t tors
  grw [reg V le_self_add, sum_le_card_nsmul _ _ (3 * δ) fun a h => by
    obtain ⟨x, y⟩ := size a (mem_window.2 fun k => (mem_window.1 h k).trans (by omega))
    simp only [l, ← len, ← q, Mod.comp_app] at x y; linarith [isoError_eq_sub (u.app a), rank_comp_le_left (u.app a) (v.app a)]] at x
  simp only [l]; rw [card_univ] at x num; rw [nsmul_eq_mul] at x
  exact (abs_sub_le ..).trans ((add_le_add x num).trans (by linarith))

end SteinbergForms.Lifting
