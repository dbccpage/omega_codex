import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.RowFolding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Matrices.SylvesterFunctionWild

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits RamanujanBound Function Submodule GaussianFoundations.Laurent QuaternionForms Matrix
open FormsAsCovers.Summit.Far.Lift (IsSylvester)
open FormsAsCovers.Summit.Near.Copy
open Grand.Lift (Carrier Stable)
open GaussianFoundations.TestsBoundedBy (odd)
open scoped ModuleCat.Algebra

variable {σ R J K ι : Type} [OpField K] [Ring R] [Algebra ℚ R] [BigLength R] {ω : σ → K} {y : K} {M M' : Carrier K R}

abbrev times (ω : σ → K) (M : Carrier K R) : Mod σ R := .of (M.φ <| ω ·) M.fin

theorem keeps_of_dvd (d : ∀ s, y ∣ ω s * y) (M : Carrier K R) : Mod.Keeps (times ω M) (M.φ y).range := by
  rintro s _ ⟨v, rfl⟩
  obtain ⟨x, e⟩ := d s
  exact ⟨M.φ x v, by simpa using! congr(M.φ $e v).symm⟩

theorem corank_corner {c : Mod σ R → ℝ} (h : IsSylvester c) {t} (C : Corner M M' t) (o : ∀ s, Lies used (ω s)) (l : Lies used y) (d : ∀ s, y ∣ ω s * y) :
    corank c (times ω M') (M'.φ y).range = t * corank c (times ω M) (M.φ y).range := by
  have k := keeps_of_dvd (R := R) d
  let f (N N' : Carrier K R) (u : N.V →ₗ[R] N'.V) (e : ∀ x, Lies used x → ∀ v, u (N.φ x v) = N'.φ x (u v)) : (k N).quot ⟶ (k N').quot :=
    (k N).map (k N') (Mod.hom (times ω N) (times ω N') u fun s => e _ (o s)) fun _ ⟨v, p⟩ => p ▸ ⟨_, (e y l v).symm⟩
  have spare (a x) (l : Lies used x) (v) : M.φ (C.m a) (M.φ x v) = M.φ x (M.φ (C.m a) v) := congr($((Rows.commute_spare (C.lies a) l).map M.φ) v)
  let i := f M' M C.i fun _ => C.comm
  let p := f M M' C.p fun x l v => (LeftInverse.injective C.p_i) (by rw [C.comm l, C.i_p, C.i_p, spare _ _ l])
  have ext {N N' : Carrier K R} {a b : (k N).quot ⟶ (k N').quot} (e : ∀ v, Mod.lin a (mkQ _ v) = Mod.lin b (mkQ _ v)) : a = b := Mod.ext ((mkQ_surjective _).forall.2 e)
  let φ : K →+* End (k M).quot := .mk' (.mk (N := End (k M).quot) (.mk (N := End (k M).quot) (fun a => f M M _ (spare a))
    (ext fun v => congrArg (mkQ _) (show M.φ (C.m 1) v = v by simp))) fun a b => ext fun v => congrArg (mkQ _) (show M.φ (C.m (a * b)) v = M.φ (C.m a) (M.φ (C.m b) v) by simp))
    fun a b => ext fun v => congrArg (mkQ _) (show M.φ (C.m (a + b)) v = M.φ (C.m a) v + M.φ (C.m b) v by simp)
  obtain ⟨V, H, L⟩ := h.exists_lift
  have := L.additive
  have key := rank_comp_action (𝟙 _) ((RingHom.mk' (H.mapEnd (k M).quot) fun _ _ => H.map_add).comp φ) (fun x => ⟨_, (Category.id_comp _).trans (Category.comp_id _).symm⟩) C.u
  rw [Category.id_comp, rank_id, L.len, C.norm] at key
  rw [(k M).corank, (k M').corank, ← key, ← L.len, ← rank_id]
  change _ = RamanujanBound.rank (H.map (φ C.u))
  have one : H.map i ≫ H.map p = 𝟙 _ := by rw [← H.map_comp, show i ≫ p = 𝟙 _ from ext fun v => congrArg (mkQ _) (C.p_i v), H.map_id]
  rw [show φ C.u = p ≫ i from ext fun v => congrArg (mkQ _) (C.i_p v).symm, H.map_comp]
  exact le_antisymm (by simpa [one, reassoc_of% one] using rank_comp_comp_le (H.map i) (H.map p ≫ H.map i) (H.map p))
    (by simpa using rank_comp_comp_le (H.map p) (𝟙 _) (H.map i))

variable (σ) in
structure Measure where
  c (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : Mod σ R → ℝ
  isSylvester (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : IsSylvester (c R)
  le (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (X : Mod σ R) : c R X ≤ len X.obj

namespace Measure

variable (μ : Measure σ)

abbrev val (ω : σ → K) (M : Carrier K R) (y : K) : ℝ := corank (μ.c R) (times ω M) (M.φ y).range

theorem val_quot {X} (s : Stable (.range M.φ) X) (d : ∀ s, y ∣ ω s * y) : corank (μ.c R) (times ω M) ((M.φ y).range ⊔ X) = μ.val ω (M.quot s) y := by
  refine .trans (congrArg _ ?_) (corank_comap (μ.isSylvester R) (Mod.hom (times ω M) (times ω (M.quot s)) X.mkQ fun _ _ => rfl) X.mkQ_surjective (keeps_of_dvd d _))
  exact (sup_comm ..).trans ((comap_map_mkQ ..).symm.trans (congrArg (comap X.mkQ) ((range_liftQ ..).trans (LinearMap.range_comp ..)).symm))

theorem val_sub {X} (s : Stable (.range M.φ) X) (d : ∀ s, y ∣ ω s * y) : Mod.Keeps (times ω M) (X.map (M.φ y)) ∧
    corank (μ.c R) (times ω M) (X.map (M.φ y)) ≤ μ.val ω (M.sub s) y + μ.val ω (M.quot s) 0 := by
  have k : Mod.Keeps (times ω M) (X.map (M.φ y)) := by
    rintro t _ ⟨v, m, rfl⟩
    obtain ⟨x, e⟩ := d t
    exact ⟨M.φ x v, s _ ⟨x, rfl⟩ v m, by simpa using! congr(M.φ $e v).symm⟩
  refine ⟨k, (corank_le (μ.isSylvester R) (Mod.hom (times ω (M.sub s)) (times ω M) X.subtype fun _ _ => rfl) k).trans_eq (congrArg₂ _ (congrArg _ ?_) ?_)⟩
  · exact Submodule.ext fun v => ⟨fun ⟨w, m, e⟩ => ⟨⟨w, m⟩, Subtype.ext e⟩, fun ⟨w, e⟩ => ⟨w.1, w.2, congr($e.1)⟩⟩
  rw [← μ.val_quot s (by simp)]
  refine congrArg _ (show X.map (M.φ y) ⊔ X.subtype.range = _ from ?_)
  simpa using map_le_iff_le_comap.2 (s _ ⟨y, rfl⟩)

variable [Algebra ℚ K]

theorem exists_scalar (ω : J → σ → K) (o : ∀ j s, Lies (.range odd ∩ used) (ω j s)) : ∃ (C : Near.Copy K) (e : J → C.L),
    (∀ j, e j * e j = e j ∧ Lies (.range odd) (e j)) ∧ (∀ j k y, (∀ s, y * ω j s = ω k s * y) → e k ∣ C.T y * e j) ∧
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (M : Carrier K R), 0 < (moduleLength R M.V).toReal ∧ ∀ j y, Lies (.range odd ∩ used) y → (∀ s, y ∣ ω j s * y) →
      ∃ v, ‖v‖ = 1 - μ.val (ω j) M y / (moduleLength R M.V).toReal ∧ QuaternionForms.img (C.T y) ⊔ QuaternionForms.img (e j) = QuaternionForms.img v := by
  let I := {x : J × K // Lies (.range odd ∩ used) x.2 ∧ ∀ s, x.2 ∣ ω x.1 s * x.2}
  let zero (j) : I := ⟨(j, 0), lies_zero, by simp⟩
  obtain ⟨ρ, ⟨R, _, _, _, M, pos, gives⟩, grow⟩ := exists_gives (f := fun _ _ _ _ M (i : I) => μ.val (ω i.1.1) M i.1.2) fun C i =>
    corank_corner (μ.isSylvester _) C (fun _ => (o ..).mono inf_le_right) (i.2.1.mono inf_le_right) i.2.2
  let w : Wish K := ⟨J, I, fun j => 1 - ρ (zero j), fun y j k => ∀ s, y * ω j s = ω k s * y, (·.1.2), (·.1.1), (1 - ρ ·), (·.2.1.mono inf_le_left)⟩
  have fair (W : Grand.Lift.Values) (ψ : K →+* W.End) (𝒳 : Set W.Sub) (all : ∀ i : I, μ.val (ω i.1.1) (carrier W ψ) i.1.2 = (moduleLength W.R W.V).toReal * ρ i)
      (each : ∀ X ∈ 𝒳, ∃ s : Stable (.range ψ) X, (∀ i : I, μ.val (ω i.1.1) ((carrier W ψ).sub s) i.1.2 = (moduleLength W.R X).toReal * ρ i) ∧
        ∀ i : I, μ.val (ω i.1.1) ((carrier W ψ).quot s) i.1.2 = (moduleLength W.R (W.V ⧸ X)).toReal * ρ i) : Nonempty (w.ProportionalSubspaces W ψ 𝒳) := by
    obtain ⟨g, Z, nat, size⟩ := exists_natural (μ.isSylvester W.R) (μ.le _) fun j s => ψ (ω j s)
    have p := W.pos
    have whole (i : I) : g.next.rel (Z i.1.1 ⊔ g.sub (ψ i.1.2).range) = 1 - ρ i :=
      (size _ _ (keeps_of_dvd i.2.2 (carrier W ψ))).trans (congrArg _ ((congrArg (· / _) (all i)).trans (by field_simp)))
    have parts (X : W.Sub) : (moduleLength W.R (W.V ⧸ X)).toReal = (moduleLength W.R W.V).toReal - (moduleLength W.R X).toReal := by
      have e := moduleLength_eq_add_quotient X
      rw [e, ENNReal.toReal_add (W.fin_sub _) (ENNReal.add_ne_top.1 (e ▸ W.fin)).2]; ring
    have sum (i : I) (X) (m : X ∈ 𝒳) : g.next.rel ((g.sub (ψ i.1.2).range ⊔ Z i.1.1) ⊓ g.sub X) = (1 - ρ i) * W.rel X := by
      obtain ⟨s, -, q⟩ := each X m
      have a := g.next.rel_sup_add_inf (Z i.1.1 ⊔ g.sub (ψ i.1.2).range) (g.sub X)
      rw [sup_assoc, ← SupHomClass.map_sup, whole, g.rel, size _ _ ((keeps_of_dvd i.2.2 (carrier W ψ)).sup fun _ => s _ ⟨_, rfl⟩),
        show corank _ _ _ = _ from (μ.val_quot (M := carrier W ψ) s i.2.2).trans (q i), parts] at a
      rw [sup_comm, eq_sub_of_add_eq' a, Grand.Lift.Values.rel]; field_simp; ring
    have free (j X) (m : X ∈ 𝒳) : g.next.rel (Z j ⊓ g.sub X) = (1 - ρ (zero j)) * W.rel X := by simpa [zero] using sum (zero j) X m
    refine ⟨g, Z, fun j f c => nat j j f fun _ => (c _).symm, fun ψ' y j k same e => nat j k _ fun s => by
      rw [← same _ ((o j s).mono inf_le_left), ← same _ ((o k s).mono inf_le_left), ← _root_.map_mul, e s, _root_.map_mul], free, sum, fun (i : I) X m => ?_⟩
    obtain ⟨s, r, q⟩ := each X m
    obtain ⟨k, l⟩ := μ.val_sub (M := carrier W ψ) s i.2.2
    have base : g.next.rel (Z i.1.1) = 1 - ρ (zero i.1.1) := by simpa [zero] using whole (zero i.1.1)
    change g.next.rel (Z i.1.1 ⊔ g.sub (X.map (ψ i.1.2))) = g.next.rel (Z i.1.1) + (1 - ρ i - (1 - ρ (zero i.1.1))) * W.rel X
    refine le_antisymm ?_ ?_
    · have mono {A B : g.next.Sub} (l : A ≤ B) : g.next.rel A ≤ g.next.rel B := div_le_div_of_nonneg_right (ENNReal.toReal_mono (g.next.fin_sub _) (moduleLength_mono l)) ENNReal.toReal_nonneg
      have le := OrderHomClass.mono g.sub (map_le_iff_le_comap.2 (s _ ⟨i.1.2, rfl⟩) : X.map (ψ i.1.2) ≤ X)
      have a := g.next.rel_sup_add_inf (Z i.1.1 ⊓ g.sub X) (g.sub (X.map (ψ i.1.2)))
      rw [inf_assoc, inf_of_le_right le] at a
      have b := mono (A := Z i.1.1 ⊓ g.sub X ⊔ g.sub (X.map (ψ i.1.2))) (B := (g.sub (ψ i.1.2).range ⊔ Z i.1.1) ⊓ g.sub X)
        (sup_le (inf_le_inf_right _ le_sup_right) (le_inf (le_sup_of_le_left (OrderHomClass.mono g.sub LinearMap.map_le_range)) le))
      linarith [g.next.rel_sup_add_inf (Z i.1.1) (g.sub (X.map (ψ i.1.2))), sum i X m, free i.1.1 X m]
    rw [r i, show μ.val (ω i.1.1) ((carrier W ψ).quot s) 0 = _ from q (zero i.1.1), parts] at l
    rw [size _ _ k, base]
    refine le_trans (le_of_eq ?_) (sub_le_sub_left (div_le_div_of_nonneg_right l p.le) 1)
    rw [Grand.Lift.Values.rel]; field_simp; ring
  obtain ⟨C, e, idem, maps, sum⟩ := Wish.exists_copy (w := w) fun W ψ => (grow W ψ).imp fun g k => fair _ _ _ k.1 fun _ ⟨X, s, e⟩ => by
    subst e; exact ⟨g.stable s, k.2 X s⟩
  refine ⟨C, e, idem, fun _ _ _ h => maps h, R, ‹_›, ‹_›, ‹_›, M, pos, fun j y l d => ?_⟩
  rw [show μ.val (ω j) M y = _ from gives ⟨(j, y), l, d⟩, mul_div_cancel_left₀ _ pos.ne']
  exact sum ⟨(j, y), l, d⟩

variable [Fintype ι] [DecidableEq ι]

theorem power_fin (M : Carrier K R) : moduleLength R (ι → M.V) ≠ ⊤ := ((moduleLength_pi_le (R := R) fun _ : ι => M.V).trans_lt (by simp [lt_top_iff_ne_top, M.fin, ENNReal.mul_eq_top])).ne

abbrev value (ω : σ → Matrix ι ι K) (M : Carrier K R) (y : Matrix ι ι K) : ℝ :=
  corank (μ.c R) (.of (fun s => mat M.φ (ω s)) (power_fin M)) (mat M.φ y).range

attribute [local instance] Abelian.hasFiniteBiproducts in
theorem value_fold {Θ y : Matrix ι ι K} {f : Matrix ι ι K → K} {ω : σ → Matrix ι ι K} (sq : Θ * Θ = 1) (diag : ∀ x, Θ * x.map deep * Θ = diagonal fun _ => f x) (M : Carrier K R)
    (d : ∀ s, f y ∣ f (ω s) * f y) : μ.value ω ⟨M.V, M.φ.comp deep, M.fin⟩ y = Fintype.card ι * μ.val (f <| ω ·) M (f y) := by
  have scalar (x v a) : mat M.φ (diagonal fun _ : ι => x) v a = M.φ x (v a) := by rw [mat_apply, Fintype.sum_eq_single a fun b n => by simp [n.symm], diagonal_apply_eq]
  have twice (v) : mat M.φ Θ (mat M.φ Θ v) = v := funext fun a => by rw [mat_mat, sq, ← diagonal_one, scalar]; simp
  have comm (x v a) : mat M.φ Θ (mat (M.φ.comp deep) x v) a = M.φ (f x) (mat M.φ Θ v a) := by rw [← scalar, ← diag, ← mat_mat, twice, ← mat_mat]; rfl
  have k := keeps_of_dvd d M
  obtain ⟨V, H, L⟩ := (μ.isSylvester R).exists_lift
  have := L.additive
  refine (corank_sum (μ.isSylvester R) (Q := fun _ : ι => k.quot) (fun a => Mod.hom (.of (fun s => mat (M.φ.comp deep) (ω s)) (power_fin M)) (times (f <| ω ·) M)
    (.proj a ∘ₗ mat M.φ Θ) (fun _ _ => comm ..) ≫ k.π) (fun w => ?_) fun v => ⟨?_, fun z => ?_⟩).trans ?_
  · obtain ⟨w, rfl⟩ := (mkQ_surjective _).comp_left w
    exact ⟨mat M.φ Θ w, fun a => congr(mkQ _ ($(twice w) a))⟩
  · rintro ⟨w, rfl⟩ a; exact (Quotient.mk_eq_zero _).2 ⟨_, (comm y w a).symm⟩
  · choose w e using fun a => (Quotient.mk_eq_zero _).1 (z a)
    exact ⟨mat M.φ Θ w, LeftInverse.injective twice (funext fun a => (comm ..).trans (by rw [twice]; exact e a))⟩
  rw [← L.len, len_congr (H.mapBiproduct _), len_biproduct, val, k.corank]; simp [L.len]

theorem exists_copy {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)] (ω : ∀ j, σ → Matrix (ι j) (ι j) K)
    (o : ∀ j s a b, Lies (.range odd) (ω j s a b)) : ∃ (C : Near.Copy K) (Z : ∀ j, Matrix (ι j) (ι j) C.L), (∀ j a b, Lies (.range odd) (Z j a b)) ∧
      (∀ j k (x : Matrix (ι k) (ι j) K), (∀ s, x * ω j s = ω k s * x) → Mx.img (x.map C.T * Z j) ≤ Mx.img (Z k)) ∧
      ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (M : Carrier K R), 0 < (moduleLength R M.V).toReal ∧ ∀ j y, (∀ a b, Lies (.range odd) (y a b)) →
        (∀ s, y ∣ ω j s * y) → Mx.rk (fromCols (y.map C.T) (Z j)) = Fintype.card (ι j) - μ.value (ω j) M y / (moduleLength R M.V).toReal := by
  have U (j) : Near.Copy.Units K (ι j) := Nonempty.some <|
    let ⟨e, _, a, b, _⟩ := Hall.Glue.exists_fresh_units (R := K) Set.countable_empty (ι j) Empty.elim; ⟨e, a, b⟩
  let V (j) := (U j).map aside
  let Θ (j) : Matrix (ι j) (ι j) K := (V j).left (.refl _)
  let f (j) (x : Matrix (ι j) (ι j) K) := (V j).fold (.refl _) (.refl _) (x.map deep)
  let F {j k} (x : Matrix (ι k) (ι j) K) := Θ k * x.map deep * Θ j
  have sq (j) {γ : Type} (y : Matrix (ι j) γ K) : Θ j * (Θ j * y) = y := (V j).left_right (.refl _) y
  have diag (j x) : F x = diagonal fun _ : ι j => f j x := Units.right_left (U := V j) (p := .refl _) (q := .refl _) fun _ _ _ _ => commute_aside ..
  have mul {i j k} (x : Matrix (ι k) (ι j) K) (y : Matrix (ι j) (ι i) K) : F (x * y) = F x * F y := by simp only [F, Matrix.map_mul, Matrix.mul_assoc, sq]
  have lies (j x) (o : ∀ a b, Lies (.range odd) (x a b)) : Lies (.range odd ∩ used) (f j x) := by
    have := Rows.lies_mul' (Rows.lies_mul' (x := Θ j) (y := Matrix.map x deep) (fun _ _ => lies_aside _) fun a b => lies_deep (o a b)) (y := Θ j) (fun _ _ => lies_aside _)
      (Classical.arbitrary _) (Classical.arbitrary _)
    rwa [show Θ j * _ * Θ j = _ from diag j x, diagonal_apply_eq] at this
  obtain ⟨C, e, idem, maps, R, _, _, _, M, pos, size⟩ := μ.exists_scalar (fun j s => f j (ω j s)) fun j s => lies j _ (o j s)
  have keep (c : K) : moveHom halfOddEmbedding (Grand.Variety.ev c) = Grand.Variety.ev c := move_eq_self _ (Grand.Variety.lies_ev c) (Set.forall_mem_range.2 halfOddEmbedding_even)
  have fits (j) : ((V j).map C.T).Fits (.refl _) (e j) := ((V j).map C.T).left_right (.refl _) _
  refine ⟨⟨C.L, C.j, C.T.comp deep, fun c => .trans (congrArg C.T (by rw [deep, RingHom.comp_apply, keep, keep])) (C.const c), fun o => C.lies (lies_halfOddEmbedding (lies_halfOddEmbedding o))⟩,
    fun j => ((V j).map C.T).unfold (.refl _) (e j), fun j a b => ?_, fun j k x h => ?_, R, ‹_›, ‹_›, ‹_›, ⟨M.V, M.φ.comp deep, M.fin⟩, pos, fun j y l d => ?_⟩
  · have l (a b) : Lies (.range odd) (((V j).map C.T).u a b) := C.lies_odd ((lies_aside _).mono inf_le_left)
    refine Rows.lies_mul' (Rows.lies_mul' ?_ fun _ _ => ?_) ?_ ..
    exacts [fun _ _ => l .., by rw [diagonal_apply]; split; exacts [(idem _).2, lies_zero], fun _ _ => l ..]
  · choose c q using fun a b => maps j k (F x a b) fun s => by simpa only [mul, diag, mul_diagonal, diagonal_mul] using congr(F $(h s) a b)
    dsimp only
    rw [Mx.img_mul, (fits j).img (idem j).1, ← Mx.img_mul, (fits k).img (idem k).1]
    refine (congrArg Mx.img ?_).le.trans (img_mul_le _ (.of c))
    rw [Matrix.mul_assoc, show (diagonal fun _ : ι k => e k) * Matrix.of c = (F x).map C.T * diagonal fun _ : ι j => e j from Matrix.ext fun a b => by simp [q], ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    refine congrArg (· * _) (.trans (Matrix.map_mul (L := x.map deep) (M := Θ j) (f := C.T)).symm (.trans ?_ (Matrix.map_mul (L := Θ k) (M := F x) (f := C.T))))
    simp only [F, Matrix.mul_assoc, sq]
  replace d (s) : f j y ∣ f j (ω j s) * f j y := let ⟨c, q⟩ := d s; ⟨f j c, by
    have := congrArg F q
    rw [mul, mul] at this
    simpa [diag] using congr($this (Classical.arbitrary _) (Classical.arbitrary _))⟩
  obtain ⟨v, a, b⟩ := size j _ (lies j y l) d
  refine ((fits j).rank (p := .refl _) (x := y.map (C.T.comp deep)) (v := v) (idem j).1 (fun _ _ _ _ => (commute_aside ..).map C.T) (by rw [← b]; simp [f, Units.fold])).trans ?_
  rw [a, μ.value_fold (Θ := Θ j) (f := f j) (by simpa using sq j (1 : Matrix (ι j) (ι j) K)) (diag j) M d]; ring

end Measure

end FormsAsCovers.Summit.Prime.Lift
