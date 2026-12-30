import Gln.GaussianModel.Varieties.Relation.JetUpperBound
import Gln.GaussianModel.Varieties.Relation.Square
import Gln.GaussianModel.Varieties.CycleClasses.Windows
import Gln.GaussianModel.Varieties.CycleClasses.ModulesWithClass

noncomputable section
set_option synthInstance.maxSize 512
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent TensorProduct
open _root_.GaussianVarieties.Class (Middle Chained tower blend)
open Fintype (card)
variable {S : Blocks} {F R α κ ν J : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [DecidableEq α] [Fintype κ] [Fintype ν] [Fintype J]

namespace Omega
variable {n a g l : ℕ} {δ : ℕ → ℝ} {P : Pairing Qbar R R R} {W : Problem S R α} {d e : S.ι → ℤ} {f : Matrix ν (Middle S n a l) (S.Ring ⊗[Qbar] S.Ring)}

set_option backward.isDefEq.respectTransparency false in
theorem chained_mul (c : S.Ring ⊗[Qbar] S.Ring) {v} (h : Chained S n a δ l v) : Chained S n a δ l (c * v ·) :=
  have _ (j) : ((S.var Qbar).prod (S.var Qbar)).Homog (S.thick n (δ j)) := inferInstanceAs (RamanujanBound.Variety.Homog _ ((S.embedded Qbar).thick _))
  (Jets.mem_chain ..).1 (Submodule.smul_mem _ (id (α := ((S.var Qbar).prod (S.var Qbar)).A) c) ((Jets.mem_chain ..).2 h))

omit [DecidableEq α] in
theorem sol_eq : rows S R α d ⊓ Class.sols (S.units n) W = W.sol (S.units n) d := by
  simpa only [Class.solutions_eq, show W.map id = W from Set.image_id _] using rows_inf (P := W) (n := n) (g := d) id

open Marked in
theorem exists_sections (fin : W.Finite) (chain : ∀ r, Chained S n a δ l (f r)) (deg : ∀ r w, f r w ∈ Submodule.map₂ (TensorProduct.mk ..) (S.sections e) (S.sections e))
    (sum : ∀ k, d k + e k = S.degree n g k) : letI Z := tower n a g δ l (.of n P.right W)
    ∃ m : Matrix (ν × α × S.Index d) Z.ι _, (∀ p, m p ∈ rows S R _ e ∧ P.right.toLinearMap.rTensor _ ∘ m p ∈ Z.val) ∧
      ∃ E : _ →ₗ[R] Middle S n a l → BivariateModule S R (κ × α), ∀ (A : Submodule R (κ → _)) r, ∀ v ∈ A, ∀ u ∈ W.sol (S.units n) d,
        (fun w k => blend P (v k.1) (u k.2) * 1 ⊗ₜ f r w) ∈ (spanned P.right m (extend P.left A)).map E := by
  classical
  have := Class.exists_tower n a g δ (.of n P.right W) l
  generalize tower n a g δ l (.of n P.right W) = Z at *
  obtain ⟨i, mem⟩ := this
  obtain ⟨u, span⟩ := exists_spanning fin (S.units n) d
  have sol (j) := Problem.mem_sol.1 (span.ge (Submodule.subset_span ⟨j, rfl⟩))
  let θ := P.right.toLinearMap.rTensor S.Ring
  have nat {M N : Type} [AddCommGroup M] [Module Qbar M] [AddCommGroup N] [Module Qbar N] (φ : M →ₗ[Qbar] N) (x) :
    φ.baseChange R (P.right.toLinearMap.rTensor _ x) = P.right.toLinearMap.rTensor _ (φ.baseChange R x) := by induction x <;> simp [*]
  have slices (l x) : slice l (θ x) = slice (l ∘ₗ P.right.toLinearMap) x := by induction x <;> simp_all [θ]
  let φ (r w) := LinearMap.mulRight Qbar (f r w) ∘ₗ TensorProduct.mk Qbar S.Ring S.Ring 1
  choose m dm eq using fun r j w => (mem_map₂_iff (E := S.sections e) (g := S.degree n g) (z := fun k => (φ r w).baseChange R (u j k))).1 fun k => mem_baseChange.2 fun l => by
    rw [slice_baseChange]; show (1 : S.Ring) ⊗ₜ[Qbar] slice l (u j k) * f r w ∈ _
    refine prod_induction (deg r w) (by simp) (fun x y p q => ?_) fun _ _ a b => by rw [mul_add]; exact add_mem a b
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact Submodule.apply_mem_map₂ (TensorProduct.mk ..) p (Blocks.mul_mem_sections (mem_baseChange.1 ((sol j).1 k) l) q sum)
  replace eq (r j w k) : expand (S.degree n g) k (θ <| m r j w ·) = (φ r w).baseChange R (θ (u j k)) := by
    rw [nat, ← congrFun (eq r j w) k]; simp only [spread, LinearMap.pi_apply, expand_apply, θ, nat, map_sum]
  refine ⟨fun p y => m p.1 p.2 (i.symm y).1 (i.symm y).2, fun ⟨r, j⟩ => ⟨fun _ _ => dm .., (mem _).2 ?_⟩,
    .pi fun w => .pi fun k => expand (S.degree n g) k.2 ∘ₗ ⟨⟨fun s x => s (i (w, x)) k.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun A r v hv x hx => ?_⟩
  · simp only [Function.comp, Equiv.symm_apply_apply]
    refine ⟨fun w ψ => ?_, fun k l => ?_⟩
    · have s : θ ∘ u j ∈ solutions n P.right W := mem_solutions.2 fun c k => mem_baseChange.2 fun l => by
        have (x c : _) : θ x * P.right c ⊗ₜ 1 = θ (x * c ⊗ₜ 1) := by induction x <;> simp_all only [map_add, add_mul]; simp [θ]
        simp only [Function.comp, this, ← map_sum θ, slices]; exact mem_baseChange.1 ((sol j).2 c k) _
      rw [← first_spread, show spread _ _ = _ from funext (eq r j w)]
      show first ψ (fun k => (LinearMap.mulRight Qbar (f r w) ∘ₗ _).baseChange R _) ∈ solutions n P.right W
      induction f r w with
      | tmul x y =>
        convert closed_solutions (ψ x • y) _ s; funext k
        simp only [first, LinearMap.compLeft_apply, Function.comp, mul_apply]; induction θ (u j k) with | tmul => simp | add _ _ a b => simp only [map_add, add_mul, a, b]
      | add _ _ x y =>
        convert add_mem x y; rw [← map_add]; exact congrArg _ (funext fun k => by rw [Pi.add_apply, ← LinearMap.add_apply, ← LinearMap.baseChange_add]; congr 2; ext; simp [mul_add])
    · convert chained_mul (1 ⊗ₜ slice l (θ (u j k))) (chain r) using 2 with w
      exact (congrArg (slice l) (eq r j w k)).trans (slice_baseChange ..)
  have dist (x y z : R ⊗[Qbar] (S.Ring ⊗[Qbar] S.Ring)) : (x + y) * z = x * z + y * z := add_mul x y z
  rw [span] at hx
  induction hx using Submodule.span_induction with
  | zero => convert Submodule.zero_mem (R := R) _; simp; exact zero_mul (M₀ := R ⊗[Qbar] (S.Ring ⊗[Qbar] S.Ring)) _
  | add _ _ _ _ a b => convert add_mem a b; simp [dist]
  | smul c x _ a =>
    convert Submodule.smul_mem _ (P.right c) a with w k
    simp only [Pi.smul_apply, ← smul_mul_assoc]; congr 1
    exact (v k.1).inductionOn (fun a _ => (x k.2).inductionOn (by simp [smul_tmul', (P.commute a c).left_comm]) fun _ _ a b => by simp only [smul_add, map_add, a, b])
      fun _ _ a b => by simp only [smul_add, map_add, LinearMap.add_apply, a, b]
  | mem _ h =>
    obtain ⟨j, rfl⟩ := h
    refine ⟨fun y k => P.left.toLinearMap.rTensor _ (v k) * θ (m r j (i.symm y).1 (i.symm y).2), ⟨Pi.single (r, j) (P.left.toLinearMap.rTensor _ ∘ v), fun p _ => ?_,
      funext fun y => (LinearMap.sum_apply ..).trans ((Finset.sum_eq_single (r, j) (by simp +contextual [-Prod.forall]) (by simp)).trans (by ext; simp [θ]))⟩, funext₂ fun w k => ?_⟩
    · rw [Pi.single_apply]; split_ifs; exacts [Submodule.subset_span ⟨v, hv, rfl⟩, zero_mem _]
    have (x : R ⊗[Qbar] S.Ring) (s) : expand (S.degree n g) k.2 (x * s ·) = ((TensorProduct.mk Qbar S.Ring S.Ring).flip 1).baseChange R x * expand (S.degree n g) k.2 s := by
      simp only [expand_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => x.inductionOn (fun _ _ => (s (k.2, p)).inductionOn (by simp) fun _ _ a b => by simp only [mul_add, map_add, a, b])
        fun _ _ a b => by simp only [add_mul, map_add, a, b]
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]; rw [this, eq]
    exact (v k.1).inductionOn (fun _ _ => (u j k.2).inductionOn (by simp [θ, φ, ← mul_assoc]) fun _ _ a b => by simp only [mul_add, dist, map_add, a, b])
      fun _ _ a b => by simp only [dist, map_add, LinearMap.add_apply, a, b]

set_option backward.isDefEq.respectTransparency false
open _root_.GaussianVarieties.Class in
theorem exists_spanned {A M : (S.var Qbar).Rep R} [Spaced A] [Spaced M] {V : Submodule R (κ → _)} {ι' ι} (r' : Realises A V ι') (r : Realises M (sols (S.units n) W) ι) {s t G b}
    (B : P.Boxes (A.twist s) (M.twist t) G b) (fin : W.Finite) (chain : ∀ r, Chained S n a δ l (f r))
    (deg : ∀ r w, f r w ∈ Submodule.map₂ (TensorProduct.mk ..) (S.sections e) (S.sections e)) (sum : ∀ k, d k + e k = S.degree n g k) {p q : ((S.var Qbar).prod (S.var Qbar)).G} {d'}
    (h₁ : (S.embedded Qbar).degree d' = p.1 + s) (h₂ : (S.embedded Qbar).degree d = p.2 + t) {T : Type} [AddCommGroup T] [Module R T] (v : T →ₗ[R] Middle S n a l → G)
    (inj : Function.Injective v) (im : ∀ z, (∀ w, v z w ∈ G.deg q) ∧ ∃ y : ν → G, (∀ r, y r ∈ G.deg p) ∧ v z = mulMat (X := (S.var Qbar).prod (S.var Qbar)) G f y) :
    letI Z := tower n a g δ l (.of n P.right W)
    ∃ m : Matrix (ν × α × S.Index d) Z.ι _, (∀ p, m p ∈ rows S R _ e ∧ P.right.toLinearMap.rTensor _ ∘ m p ∈ Z.val) ∧
      rdim R T ≤ rdim R (spanned P.right m (extend P.left (rows S R κ d' ⊓ V))) := by
  obtain ⟨m, mem, E, key⟩ := exists_sections (P := P) (κ := κ) fin chain deg sum
  obtain ⟨C, hC⟩ := exists_ambient (M := A.twist _) (M' := M.twist _) ι' ι B
  obtain ⟨J, one, hJ, -⟩ := hC.twisted (d₁ := q.1 + s) (d₂ := q.2 + t) r' r B q rfl rfl
  have : FinDim R (extend P.left (rows S R κ d' ⊓ V)) := Marked.finDim_of_le (B := rows S R κ d') <| Submodule.span_le.2 <| by
    rw [← range_comb]; rintro _ ⟨_, ⟨⟨z, rfl⟩, -⟩, rfl⟩; exact ⟨P.left ∘ z, funext <| by simp [comb_apply]⟩
  have : FinDim R (spanned P.right m (extend P.left (rows S R κ d' ⊓ V))) := inferInstanceAs (FinDim R (Submodule.map ..))
  refine ⟨m, mem, (realDim_le_of_injective ((C.compLeft _ ∘ₗ v).codRestrict ((spanned P.right m (extend P.left (rows S R κ d' ⊓ V))).map E)
    fun z => ?_) ((injective_iff_map_eq_zero _).2 fun z h => ?_)).trans (Marked.realDim_map_le₂ (g := E))⟩
  · obtain ⟨y, d, e⟩ := (im z).2
    convert sum_mem (t := .univ) fun j _ => Submodule.mem_comap.1 <| (B.part p.1 p.2).span (.comap (.pi fun w => mul R _ (f j w) ∘ₗ C ∘ₗ ⟨⟨(·.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩)
      ((spanned P.right m (extend P.left (rows S R κ d' ⊓ V))).map E))
      (fun x y => (funext₂ fun w k => congrArg (· * 1 ⊗ₜ f j w) (hC x.1 y.1 k).symm).subst (motive := (· ∈ Submodule.map E _))
        (key _ j _ ((r'.level d').le ⟨x.1, h₁ ▸ x.2, rfl⟩) _ (sol_eq.le ((r.level _).le ⟨y.1, h₂ ▸ y.2, rfl⟩)))) ⟨y j, d j⟩
    ext w k : 2
    simp only [LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp, e, mulMat, LinearMap.pi_apply, LinearMap.sum_apply, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hC.smul B r'.smul r.smul (.id _) (fun _ _ => rfl) ..
  · refine (map_eq_zero_iff v inj).1 (funext fun w => congrArg RamanujanBound.Variety.Rep.Part.val ((injective_iff_map_eq_zero _).1 one ⟨v z w, (im z).1 w⟩
      (funext₂ fun p q => (Module.forall_dual_apply_eq_zero_iff Qbar _).1 fun r => ?_)))
    obtain ⟨φ, a⟩ := exists_coord (S.basis _) p.2
    obtain ⟨ψ, b⟩ := exists_coord (S.basis _) q.2
    simpa [a, b, Finsupp.single_apply] using congr(ψ (Class.ev φ (Class.ev r $((hJ ⟨v z w, (im z).1 w⟩ (p.1, q.1)).symm.trans congr(($h).1 w (p.1, q.1))))))

end Omega

set_option backward.isDefEq.respectTransparency false

namespace Class
open RamanujanBound RamanujanBound.Variety Family
open Omega (rows)
variable {γ : Germs F R}

theorem exists_probe_rows_inf_eq {t} {b L : ℕ} {n : ℤ} (x : ∀ i, Window S γ t L i) (h : Tendsto (fun i => (x i).η) γ.filter (𝓝 0)) (l : n ≤ b ∧ b + n.toNat ≤ L) {P} (usual : Usual (S.var Qbar) (Pairing.symm P)) :
    ∃ (M : ℕ → (S.var Qbar).Rep R) (_ : ∀ i, Spaced (M i)) (p : Probe (S.var Qbar) γ n), p.P = P ∧ (∀ i, p.w i = card (x i).κ) ∧
      (∀ i, p.A i = (M i).twist ((S.embedded Qbar).degree (S.degree (γ.n i) (t + b)))) ∧
      ∀ i, ∃ V ι, Realises (M i) V ι ∧ ∀ a ∈ Finset.Icc 0 (L + S.width + 1 : ℤ), rows S R _ (S.degree (γ.n i) (t + a)) ⊓ V = (x i).A a := by
  choose M _ V ι r eq using fun i => (x i).out.exists_rep (S.var Qbar) (.Icc 0 (L + S.width + 1))
  have deg (i j) : j • (axesAt (S.var Qbar) γ id i).deg + (S.embedded Qbar).degree (S.degree (γ.n i) (t + b)) = (S.embedded Qbar).degree (S.degree (γ.n i) (t + (b + j))) := by
    rw [degree_eq, degree_eq, ← add_assoc, add_smul _ j, add_comm]; rfl
  refine ⟨M, ‹_›, ⟨P, usual, ⟨fun i => (M i).twist _⟩, _, fun i => Nat.cast_pos.2 (Fintype.card_pos (α := (x i).κ)), fun j => ?_, fun j k => ?_⟩, rfl, fun _ => rfl, fun _ => rfl,
    fun i => ⟨_, _, r i, eq i⟩⟩
  · obtain ⟨C, C0, le⟩ := S.exists_finrank_le fun _ => (t + (b + j) : ℤ)
    refine ⟨C, C0.le, fun i => ?_⟩
    rw [dim_twist, deg, (r i).dim, ← γ.vol_stages]
    grw [realModuleDim_mono (inf_le_left.trans (Problem.sol_empty (u := 1)).ge), Problem.rdim_sol_empty_eq_card_mul, le _ _ (S.units_pos (γ.pos i)) (by simp [-Blocks.cast_units])]
    exact le_of_eq (by unfold Stages.vol; ring)
  · refine squeeze_zero (fun i => div_nonneg (div_nonneg (defect_nonneg ..) (Nat.cast_nonneg _)) (γ.volAt_pos S i).le) (fun i => ?_) h
    obtain ⟨a, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b + j by grind)
    rw [div_div, div_le_iff₀ (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (γ.volAt_pos S i)), defect_twist, deg, e]
    refine le_trans (((r i).defect _ _).trans_le ?_) (S.cast_volume _ ▸ (x i).out.defect_le a (by grind))
    rw [show (fun T : Finset (Fin (S.width + 1)) => rows S R _ (fun k => S.degree (γ.n i) (t + a) k + T.card * (S.units (γ.n (id i)) k : ℕ)) ⊓ V i) = fun T => (x i).A (a + T.card) from
      funext fun T => Eq.trans (congrArg (rows S R _ · ⊓ _) (funext fun _ => by dsimp only [Blocks.degree, id]; ring)) (eq i _ (by have := T.card_le_univ; simp at this ⊢; grind))]
    have _ (a) := Module.Finite.iff_fg.2 ((x i).out.fg a)
    rw [rdim_pi_univ_eq_sum]; rfl

end Class

open _root_.GaussianVarieties.Class RamanujanBound RamanujanBound.Variety Family in
theorem Germs.RegularFrom.generated [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] {γ : Germs F R} [γ.HasSections] {W : Problem S F α} {a₀} (h : γ.RegularFrom a₀ W) :
    ∀ᶠ a : ℕ in atTop, ∀ᶠ l in atTop, ∀ᶠ g : ℕ in atTop, ∀ (d : ℝ) (δ : List ℝ), δ.length = l → (∀ x ∈ d :: δ, 0 < x ∧ x ≤ 1) → γ.Generated W (δ.map (a + a, ·) ++ [(g, d)]) := by
  refine (eventually_block S γ).mono fun a H => H.mono fun l H => ?_
  obtain ⟨K⟩ := H (Prod.snd : Thick × ℕ → ℕ) (·.1) (·.1.2)
  obtain ⟨n, le, wide⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (K.kernel.radius 3 + margin R (S.var Qbar) : ℤ)).and (eventually_ge_atTop K.a.natAbs)).exists
  filter_upwards [eventually_ge_atTop (a₀ + n)] with g big d _ len m
  obtain ⟨δ, e⟩ := exists_steps a g m
  rw [← e, len]
  let B : Block S γ id a l fun _ => δ := ⟨K.comap (δ, ·), fun i => K.left (δ, i), fun i => K.right (δ, i)⟩
  filter_upwards [eventually_ge_atTop (n + K.a.natAbs)] with b hb u v disj
  obtain ⟨b', eb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ K.a + b by omega)
  obtain ⟨C, _, few⟩ := K.card_le
  obtain ⟨D, dim⟩ := (γ.eventually_finrank_le (S := S) fun _ => (K.a + g : ℤ)).exists
  refine ⟨b', card α * D * C, b + n, fun t ε pos => ?_⟩
  generalize hP : Pairing.copies Qbar R u v disj = P
  let Z (i) := γ.smoothed W P.right (steps a g δ l) i
  refine (exists_of_seq (γ := γ) (T := Class.Window S γ t (b + n)) (fun _ x => x.η) (p := fun i x => ∃ f : Matrix (K.ι (δ, i) × α × S.Index (S.degree (γ.n i) (K.a + g))) (Z i).ι _,
    (∀ p, f p ∈ Omega.rows S R _ (S.degree (γ.n i) (0 - K.a)) ∧ P.right.toLinearMap.rTensor _ ∘ f p ∈ (Z i).val) ∧ rdim R (Omega.cross (Omega.extend P.left (x.A b)) (Z i).val) ≤
      rdim R (Omega.spanned P.right f (Omega.extend P.left (x.A b'))) + ε * (card x.κ * S.volume (γ.n i) ^ (l + 1 + 1))) fun x small => ?_).imp
        fun η H => ⟨H.1, H.2.mono fun i k κ _ A w => ?_⟩
  swap
  · obtain _ | _ := isEmpty_or_nonempty κ
    · exact ⟨.of Empty, 0, by simp; positivity, (·.elim), by simp⟩
    obtain ⟨f, mem, le⟩ := k ⟨A, η, w⟩ (abs_of_pos H.1).le
    classical
    refine ⟨.of _, f, ?_, by rwa [show (b - b' : ℤ) = 0 - K.a by omega], by rwa [length_steps]⟩
    have x := dim i; rw [γ.round_int] at x
    have y : (card (K.ι (δ, i)) * S.volume (γ.n i) : ℝ) ≤ C * S.volume (γ.n i) ^ (l + 1) := by
      rw [S.cast_volume]; exact (few (δ, i)).trans' (mul_le_mul (by simp) (γ.vol_stages ..).ge (γ.volAt_pos S i).le (by positivity))
    simp only [length_steps, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; grw [x, mul_assoc _ C, ← y]; push_cast; linarith
  obtain ⟨M, _, p, rfl, hw, hA, real⟩ := exists_probe_rows_inf_eq (n := n) x small (by omega) (b := b) (P := P) (hP ▸ ClassSpace.box_copies disj.symm)
  have f := (follows_of_regularFrom (X := S.var Qbar) h).mono (j := g - n) (by omega)
  have near := (B.near (M := ⟨fun i => p.P.box (p.A i) ((reps _ γ (γ.chosenLift W)).twist (axesAt _ γ id) g i)⟩) (p.defect_box le absorbs f.regular f.small)).2
  rw [Order.times_times _ B.kernel.pos_le] at near
  choose V ι r eq using real
  have two (i) (j : ℤ) : j • ((γ.stages S).axes₂ (S.var Qbar) i).deg = (S.degree (γ.n i) j, S.degree (γ.n i) j) := rfl
  have boxes (i) (N : (S.var Qbar).Rep R) : ∃ c, p.P.Boxes ((M i).twist ((S.embedded Qbar).degree (S.degree (γ.n i) (t + b)))) N (p.P.box (p.A i) N) c := hA i ▸ p.P.exists_boxes ..
  choose c box using fun i => boxes i ((reps _ γ (γ.chosenLift W)).twist (axesAt _ γ id) g i)
  choose ι' q using fun i => realises_rep (S.var Qbar) (S.units (γ.n i)) (f.finite i)
  have cross (i) := B.cross i (U := .of (γ.n i) p.P.right (γ.chosenLift W i)) (r i) (q i) (degree_eq ..)
    (by have := extends_sols p.P.right (S.units (γ.n i)) (f.finite i) (S.degree (γ.n i) g); rwa [← solutions_eq] at this) (box i)
  have wp (i) := mul_pos (pow_pos (γ.volAt_pos S i) (l + 1)) (p.pos i)
  filter_upwards [((nul_times_abs_iff_tendsto wp).1 (Order.le _ near fun i => (abs_of_nonneg (sub_nonneg.2 (cross i).1)).trans_le (sub_le_sub_right (cross i).2 _))).eventually_le_const pos] with i le
  rw [div_div, div_le_iff₀ (mul_pos (wp i) (γ.volAt_pos S i)), sub_le_iff_le_add', eq i b (by simp; omega)] at le
  obtain ⟨m, mem, rank⟩ := Omega.exists_spanned (f := K.f (δ, i)) (g := g) (d := S.degree (γ.n i) (K.a + g)) (e := S.degree (γ.n i) (0 - K.a)) (d' := S.degree (γ.n i) (t + b'))
    (p := 0 + K.a • ((γ.stages S).axes₂ (S.var Qbar) i).deg) (q := 0 + (0 : ℤ) • ((γ.stages S).axes₂ (S.var Qbar) i).deg)
    (T := ((step (p.P.box (p.A i) ((reps _ γ (γ.chosenLift W)).twist (axesAt _ γ id) g i)) (B.kernel.cx i) 0).part 0).range) (r i) (q i) (box i) (f.finite i) (K.left (δ, i))
    (fun r w => (K.splits (δ, i)).left r w) (fun _ => by ring)
    (by rw [zero_add, two]; exact funext fun k => show (t + b') * _ = K.a * _ + (t + b) * _ by rw [← eb]; ring)
    (by rw [zero_add, two]; exact funext fun k => add_mul K.a g _) ⟨⟨(·.1.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩ (fun _ _ e => Subtype.ext (Rep.Part.ext e))
    fun ⟨z, y, e⟩ => ⟨Mod.mem_pi.1 z.2, y.1, Mod.mem_pi.1 y.2, congrArg Rep.Part.val e.symm⟩
  rw [eq i b' (by simp; omega)] at rank
  exact ⟨m, mem, le.trans (add_le_add rank (le_of_eq (by rw [hw, S.cast_volume]; exact show _ = ε * (_ * S.volAt (γ.n i) ^ _) by ring)))⟩

end GaussianVarieties
