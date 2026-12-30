import Gln.GaussianModel.Varieties.Jets.ThickGraphProduct

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Function CategoryTheory TensorProduct

variable {k : Type} [CommRing k] {X Y : Variety k} {S : Blocks}

section
variable (φ : X.A →ₗ[k] k) (ψ : Y.A →ₗ[k] k)

theorem ring_smul (f : Map Y X) [f.Linear] (c : k) (a) : f.ring (c • a) = c • f.ring a := map_smul f.alg c a

theorem evalFst_mul (a b) : evalFst φ ((X.snd Y).ring b * (X.fst Y).ring a) = φ a • b :=
  congrArg (evalFst φ) (show (1 ⊗ₜ b * a ⊗ₜ 1 : X.A ⊗[k] Y.A) = a ⊗ₜ b by simp)

theorem evalSnd_mul (a b) : evalSnd ψ ((X.snd Y).ring b * (X.fst Y).ring a) = ψ b • a :=
  congrArg (evalSnd ψ) (show (1 ⊗ₜ b * a ⊗ₜ 1 : X.A ⊗[k] Y.A) = a ⊗ₜ b by simp)

theorem evalFst_smul (a b r) : evalFst φ ((X.snd Y).ring b * (X.fst Y).ring a * r) = b * evalFst (φ ∘ₗ .mulLeft k a) r :=
  box_induction (fun _ _ => by rw [mul_mul_mul_comm, ← map_mul, ← map_mul, evalFst_mul, evalFst_mul, mul_smul_comm]; rfl)
    (fun _ _ a b => by simp only [mul_add, map_add, a, b]) r

theorem evalSnd_smul (a b r) : evalSnd ψ ((X.snd Y).ring b * (X.fst Y).ring a * r) = a * evalSnd (ψ ∘ₗ .mulLeft k b) r :=
  box_induction (fun _ _ => by rw [mul_mul_mul_comm, ← map_mul, ← map_mul, evalSnd_mul, evalSnd_mul, mul_smul_comm]; rfl)
    (fun _ _ a b => by simp only [mul_add, map_add, a, b]) r

theorem evalFst_snd (b r) : evalFst φ ((X.snd Y).ring b * r) = b * evalFst φ r := by
  simpa only [map_one, mul_one, LinearMap.mulLeft_one, LinearMap.comp_id] using evalFst_smul φ 1 b r

theorem eval_proj (g r) : evalFst φ ((X.prod Y).O.proj g r) = Y.O.proj g.2 (evalFst (φ ∘ₗ X.O.proj g.1) r) ∧
    evalSnd ψ ((X.prod Y).O.proj g r) = X.O.proj g.1 (evalSnd (ψ ∘ₗ Y.O.proj g.2) r) := by
  refine (X.prod Y).O.induction (fun d r h => box_deg_induction h (fun a m b n => ?_) fun _ _ a b => by simp only [map_add, a, b, and_self])
    (fun _ _ a b => by simp only [map_add, a, b, and_self]) r
  rw [(X.prod Y).O.proj_eq_ite (box_mem m n), evalFst_mul, evalSnd_mul, apply_ite (evalFst φ), apply_ite (evalSnd ψ), evalFst_mul, evalSnd_mul]
  by_cases x : d.1 = g.1 <;> by_cases y : d.2 = g.2 <;> simp [X.O.proj_eq_ite m, Y.O.proj_eq_ite n, Prod.ext_iff (y := g), x, y]

theorem evalFst_mem {g r} (h : r ∈ (X.prod Y).deg g) : evalFst φ r ∈ Y.deg g.2 :=
  box_deg_induction h (fun _ _ _ m => by rw [evalFst_mul]; exact Submodule.smul_mem _ _ m) fun _ _ a b => by rw [map_add]; exact add_mem a b

variable {β : Type} {g : X.G} (b : Module.Basis β k (X.deg g))

def coord (p : β) : X.A →ₗ[k] k := b.coord p ∘ₗ (X.O.proj g).codRestrict _ (X.O.proj_mem g)

theorem coord_self [DecidableEq β] (p q) : coord b p (b q) = if q = p then 1 else 0 :=
  (congrArg (b.coord p) (Subtype.ext (X.O.proj_of_mem (b q).2))).trans (b.repr_self_apply q p)

variable [Fintype β]

theorem sum_coord {a} (h : a ∈ X.deg g) : ∑ p, coord b p a • (b p).1 = a :=
  ((Submodule.coe_sum ..).symm.trans (congrArg Subtype.val (b.sum_repr ⟨_, X.O.proj_mem g a⟩))).trans (X.O.proj_of_mem h)

theorem sum_evalFst {h r} (m : r ∈ (X.prod Y).deg (g, h)) : ∑ p, (X.snd Y).ring (evalFst (coord b p) r) * (X.fst Y).ring (b p) = r := by
  refine box_deg_induction m (fun a m y _ => ?_) fun _ _ a b => by simp only [map_add, add_mul, sum_add_distrib, a, b]
  conv_rhs => rw [← sum_coord b m]
  simp only [evalFst_mul, map_sum, mul_sum, ring_smul, smul_mul_assoc, mul_smul_comm]

theorem exists_sum_pull {E : Y.Mod} {h ξ} (m : ξ ∈ ((X.snd Y).pull E).deg (g, h)) : ∃ v : β → E, ∑ p, (X.fst Y).ring (b p) • (X.snd Y).toPull E (v p) = ξ := by
  refine pull_induction m (fun a m y _ => ⟨fun p => coord b p a • y, ?_⟩) fun _ _ ⟨v, a⟩ ⟨w, b⟩ =>
    ⟨v + w, by simp only [Pi.add_apply, map_add, smul_add, sum_add_distrib, a, b]⟩
  conv_rhs => rw [← sum_coord b m]
  simp only [map_sum, sum_smul, ring_smul, Map.toPull_smul, smul_assoc]
  exact sum_congr rfl fun _ _ => smul_comm ..

end

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)

section
variable {J : ℕ → Ideal (X.prod X).A} {a : X.G} {β : Type} [Fintype β] {b : β → X.deg (a + a)} {l : ℕ} {f g : (Fin l → β) → (X.prod X).A}

theorem isChain_zero : IsChain J b l 0 := by
  induction l with
  | zero => exact fun _ => zero_mem _
  | succ l ih => exact fun φ => by simpa only [Pi.zero_apply, map_zero, zero_mul, mul_zero, sum_const_zero] using ⟨fun _ => zero_mem _, ih⟩

theorem IsChain.add (h : IsChain J b l f) (h' : IsChain J b l g) : IsChain J b l (f + g) := by
  induction l with
  | zero => exact fun w => add_mem (h w) (h' w)
  | succ l ih =>
    intro φ
    simp only [Pi.add_apply, map_add, add_mul, mul_add, sum_add_distrib]
    exact ⟨fun w => add_mem ((h φ).1 w) ((h' φ).1 w), ih (h φ).2 (h' φ).2⟩

theorem IsChain.smul (h : IsChain J b l f) (r : (X.prod X).A) : IsChain J b l (r • f) := by
  induction l generalizing r with
  | zero => exact fun w => Ideal.mul_mem_left _ _ (h w)
  | succ l ih =>
    refine box_induction (fun x y φ => ?_) (fun _ _ a b => by rw [add_smul]; exact a.add b) r
    simp only [Pi.smul_apply, smul_eq_mul, evalFst_smul, evalSnd_smul]
    simp only [map_mul, mul_assoc, mul_left_comm _ (𝔶 y), ← mul_sum]
    exact ⟨fun w => Ideal.mul_mem_left _ _ ((h _).1 w), ih (h _).2 _⟩

variable [∀ l, (X.prod X).Homog (J l)]

theorem IsChain.proj (h : IsChain J b l f) (d) : IsChain J b l fun w => (X.prod X).O.proj d (f w) := by
  induction l generalizing d with
  | zero => exact fun w => (X.prod X).O.proj_mem_of_mem (h w) d
  | succ l ih =>
    refine fun φ => ⟨fun w => ?_, ?_⟩
    · convert (X.prod X).O.proj_mem_of_mem ((h (φ ∘ₗ X.O.proj d.2)).1 w) (d.1, a + a) using 1
      simp only [map_sum, (eval_proj φ φ _ _).2]
      exact sum_congr rfl fun p _ => (X.O.proj_comm (X.prod X).O ((AddMonoidHom.mulRight (𝔶 (b p))).comp (𝔵 : X.A →+ _)) (Prod.mk_left_injective (a + a))
        (fun _ _ m => Set.mem_of_eq_of_mem (mul_comm (G := (X.prod X).A) ..) (box_mem m (b p).2)) d.1 _).symm
    · convert ih (h (φ ∘ₗ X.O.proj d.1)).2 (a + a, d.2) using 2
      simp only [map_sum, (eval_proj φ φ _ _).1]
      exact sum_congr rfl fun p _ => (X.O.proj_comm (X.prod X).O ((AddMonoidHom.mulLeft (𝔵 (b p))).comp (𝔶 : X.A →+ _)) (Prod.mk_right_injective (a + a))
        (fun _ _ m => Set.mem_of_eq_of_mem (mul_comm (G := (X.prod X).A) ..) (box_mem (b p).2 m)) d.2 _).symm

theorem mem_chain (J : ℕ → Ideal (X.prod X).A) [∀ l, (X.prod X).Homog (J l)] (b : β → X.deg (a + a)) (l f) : f ∈ chain J b l ↔ IsChain J b l f := by
  refine ⟨fun h => Submodule.span_induction (fun _ => And.left) isChain_zero (fun _ _ _ _ => .add) (fun r _ _ h => h.smul r) h,
    fun h => Mod.mem_of_proj_mem _ fun d => Submodule.subset_span ⟨?_, d, Mod.mem_pi.1 (Mod.proj_mem _ d f)⟩⟩
  convert h.proj d using 2 with w
  exact (Mod.proj_hom (Mod.piProj (fun _ => (X.prod X).O) w) d f).symm

end

local notation "𝔭" => Map.ring (Variety.fst X (Variety.prod X X))
local notation "𝔮" => Map.ring (Variety.snd X (Variety.prod X X))

theorem outer_mul (x y) : (outer X X).ring (𝔶 y * 𝔵 x) = 𝔮 (𝔶 y) * 𝔭 x := by rw [map_mul, pair_fst, pair_snd]; rfl

theorem outer_deg (g : X.G × X.G) : (outer X X).deg g = (g.1, 0, g.2) := Prod.ext (add_zero _) (Prod.ext (add_zero _) (zero_add _))

def evalMid (φ : X.A →ₗ[k] k) : (X.prod (X.prod X)).A →ₗ[k] (X.prod X).A := (evalFst (Y := X) φ).lTensor X.A

theorem lTensor_mul {Z : Variety k} (f : Y.A →ₗ[k] Z.A) (a b) : f.lTensor X.A ((X.snd Y).ring b * (X.fst Y).ring a) = (X.snd Z).ring (f b) * (X.fst Z).ring a :=
  show f.lTensor X.A (1 ⊗ₜ b * a ⊗ₜ 1 : X.A ⊗[k] Y.A) = (1 ⊗ₜ f b * a ⊗ₜ 1 : X.A ⊗[k] Z.A) by simp

theorem evalMid_mul (φ : X.A →ₗ[k] k) (x r) : evalMid φ (𝔮 r * 𝔭 x) = 𝔶 (evalFst φ r) * 𝔵 x := lTensor_mul ..

variable [e : Embedded X S] [base : Base X]

instance free_deg (g) : Module.Free k (X.deg g) :=
  have := base.principal; have := base.domain; have := base.flat
  have : Module.Finite k (X.deg g) := inferInstanceAs (Module.Finite k (X.O.deg g))
  inferInstance

variable (X) in
include base in
theorem nonempty_basis (g) : ∃ β : Idx, Nonempty (Module.Basis β k (X.deg g)) :=
  have := base.noetherian; have := base.domain
  have : Module.Finite k (X.deg g) := inferInstanceAs (Module.Finite k (X.O.deg g))
  ⟨.of _, ⟨Module.finBasis ..⟩⟩

variable (J : ℕ → Ideal (X.prod X).A) {a h : X.G} {β : Type} [Fintype β] (b : Module.Basis β k (X.deg (a + a))) {l : ℕ} {E : (X.prod X).Mod}

structure Model (h : X.G) (ν : E →ₗ[(X.prod X).A] (Fin l → β) → (X.prod X).A) : Prop where
  inj (m) : ν m = 0 → m = 0
  mem {g : X.G × X.G} {m} : m ∈ E.deg g → ∀ w, ν m w ∈ (X.prod X).deg (g.1 + a, g.2 + h)
  iff {g : X.G × X.G} {f} : g.1 ∈ e.cone → g.2 ∈ e.cone → (∀ w, f w ∈ (X.prod X).deg (g.1 + a, g.2 + h)) → (IsChain J b l f ↔ ∃ m ∈ E.deg g, ν m = f)

variable (ν : E →ₗ[(X.prod X).A] (Fin l → β) → (X.prod X).A)

def lifted (w : Fin l → β) : (X.snd (X.prod X)).pull E →ₗ[(X.prod (X.prod X)).A] (X.prod (X.prod X)).A :=
  (X.snd _).descLin ((𝔮).toSemilinearMap.comp (LinearMap.proj w ∘ₗ ν))

def spread : (X.snd (X.prod X)).pull E →+ (Fin (l + 1) → β) → (X.prod X).A :=
  .pi fun w => (evalMid (coord b (w 0))).toAddMonoidHom.comp (lifted ν (Fin.tail w)).toAddMonoidHom

omit e base [Fintype β] in
theorem lifted_apply (w x m) : lifted ν w (𝔭 x • (X.snd _).toPull E m) = 𝔮 (ν m w) * 𝔭 x :=
  (LinearMap.map_smul ..).trans ((congrArg (𝔭 x * ·) ((X.snd _).descLin_toPull ..)).trans (mul_comm ..))

omit e base [Fintype β] in
theorem spread_apply (w x m) : spread b ν (𝔭 x • (X.snd _).toPull E m) w = 𝔶 (evalFst (coord b (w 0)) (ν m (Fin.tail w))) * 𝔵 x :=
  (congrArg (evalMid _) (lifted_apply ..)).trans (evalMid_mul ..)

omit e base [Fintype β] in
theorem evalMid_outer (φ : X.A →ₗ[k] k) (r z) : evalMid φ ((outer X X).ring r * z) = r * evalMid φ z := by
  refine box_induction (fun x y => box_induction (fun c s => ?_) (fun _ _ a b => by simp only [mul_add, map_add, a, b]) z)
    (fun _ _ a b => by simp only [add_mul, map_add, a, b]) r
  rw [outer_mul, mul_mul_mul_comm, ← map_mul, ← map_mul, evalMid_mul, evalMid_mul, evalFst_snd, map_mul, map_mul, mul_mul_mul_comm]

omit e base [Fintype β] in
theorem spread_smul (r ξ) : spread b ν ((outer X X).ring r • ξ) = r • spread b ν ξ :=
  funext fun _ => (congrArg (evalMid _) ((lifted ν _).map_smul ..)).trans (evalMid_outer ..)

def gather (f : (Fin (l + 1) → β) → (X.prod X).A) (w : Fin l → β) : (X.prod (X.prod X)).A := ∑ p, (outer X X).ring (f (Fin.cons p w)) * 𝔮 (𝔵 (b p))

omit e base in
theorem evalMid_gather (f : (Fin (l + 1) → β) → _) (p w) : evalMid (coord b p) (gather b f w) = f (Fin.cons p w) := by
  classical
  have this (q) : evalMid (coord b p) (𝔮 (𝔵 (b q))) = if q = p then 1 else 0 := by
    have := evalMid_mul (coord b p) 1 (𝔶 1 * 𝔵 (b q))
    rw [evalFst_mul] at this
    simpa only [map_one, one_mul, mul_one, coord_self, ite_smul, one_smul, zero_smul, apply_ite 𝔶, map_zero] using this
  simp only [gather, map_sum, evalMid_outer, this, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

omit e base in
theorem isChain_succ (f : (Fin (l + 1) → β) → _) : IsChain J b (l + 1) f ↔ ∀ φ : X.A →ₗ[k] k,
    (∀ w, (evalSnd (X := X) φ).lTensor X.A (gather b f w) ∈ J (l + 1)) ∧ IsChain J b l fun w => evalFst φ (gather b f w) := by
  have this (φ c r) : (evalSnd (X := X) (Y := X) φ).lTensor X.A ((outer X X).ring r * 𝔮 (𝔵 c)) = 𝔵 (evalSnd φ r) * 𝔶 c ∧
      evalFst φ ((outer X X).ring r * 𝔮 (𝔵 c)) = 𝔵 c * 𝔶 (evalFst φ r) := by
    refine box_induction (fun x y => ?_) (fun _ _ a b => by simp only [add_mul, mul_add, map_add, a, b, and_self]) r
    rw [outer_mul, mul_right_comm, ← map_mul, lTensor_mul]
    simp only [evalFst_mul, evalSnd_mul, ring_smul, smul_mul_assoc, mul_smul_comm]
    exact ⟨congrArg _ (mul_comm ..), congrArg _ (mul_comm ..)⟩
  simp only [IsChain, gather, map_sum, this]

variable {J b ν}

omit base in
theorem Model.gather_spread (M : Model J b h ν) {g g' ξ} (m : ξ ∈ ((X.snd _).pull E).deg (g, a, g')) (w) : gather b (spread b ν ξ) w = lifted ν w ξ := by
  refine pull_induction m (fun x _ m hm => ?_) fun _ _ a b => by simp only [map_add, ← a, ← b, gather, Pi.add_apply, add_mul, sum_add_distrib]
  rw [lifted_apply, ← sum_evalFst b (M.mem hm w), map_sum, sum_mul]
  exact sum_congr rfl fun p _ => by rw [spread_apply, outer_mul, map_mul 𝔮, mul_right_comm]; rfl

theorem Model.eq_zero (M : Model J b h ν) {g g' ξ} (m : ξ ∈ ((X.snd _).pull E).deg (g, a, g')) (z : spread b ν ξ = 0) : ξ = 0 := by
  obtain ⟨γ, ⟨c⟩⟩ := nonempty_basis X g
  have q := M.gather_spread m
  simp only [z, gather, Pi.zero_apply, map_zero, zero_mul, sum_const_zero] at q
  obtain ⟨v, rfl⟩ := exists_sum_pull c m
  refine sum_eq_zero fun p _ => ?_
  rw [M.inj (v p) (funext fun w => ?_), map_zero, smul_zero]
  classical
  simpa only [map_sum, evalFst_mul, coord_self, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, map_zero] using!
    congrArg (evalFst (coord c p)) (((q w).trans (map_sum ..)).trans (sum_congr rfl fun p _ => lifted_apply ν w (c p) (v p))).symm

theorem Model.isChain {t : ℕ → S.ι → ℕ} (M : Model (fun i => e.thick (t i)) b h ν) {g g' f} (ha : a ∈ e.cone) (hg : g' ∈ e.cone)
    (good : ((thicken (X.fst X) (e.thick (t (l + 1)))).obj E).Good (g, a, g')) (hf : ∀ w, f w ∈ (X.prod X).deg (g, g' + h)) :
    IsChain (fun i => e.thick (t i)) b (l + 1) f ↔ ∃ ξ ∈ ((X.snd _).pull E).deg (g, a, g'),
      ξ ∈ (e.thick (t (l + 1))).map (cross (X.fst X)).ring • (⊤ : Submodule (X.prod (X.prod X)).A _) ∧ spread b ν ξ = f := by
  let I := (e.thick (t (l + 1))).map (cross (X.fst X)).ring
  have cr (x y) : (cross (X.fst X)).ring (𝔶 y * 𝔵 x) = 𝔮 (𝔵 y) * 𝔭 x := by rw [map_mul, pair_fst, cross_snd]
  rw [isChain_succ]
  constructor
  · intro chain
    have deg (w) : gather b f w ∈ (X.prod (X.prod X)).deg (g, a + a, g' + h) := sum_mem fun p _ => Variety.mul_mem _ ((outer X X).map_mem (hf _))
      ((X.snd _).map_mem ((X.fst X).map_mem (b p).2)) (by rw [outer_deg]; exact Prod.ext (add_zero _) (Prod.ext (zero_add _) (add_zero _)))
    obtain ⟨γ, ⟨c⟩⟩ := nonempty_basis X g
    choose v hv q using fun p => (M.iff (g := (a, g')) ha hg fun w => evalFst_mem _ (deg w)).1 (chain (coord c p)).2
    obtain ⟨ξ, m, q⟩ : ∃ ξ ∈ ((X.snd _).pull E).deg (g, a, g'), ∀ w, lifted ν w ξ = gather b f w :=
      ⟨∑ p, 𝔭 (c p) • (X.snd _).toPull E (v p), sum_mem fun p _ => Mod.smul_mem' ((X.snd _).pull E) ((X.fst _).map_mem (c p).2) ((X.snd _).toPull_mem (hv p))
        (Prod.fst_add_snd (g, a, g')), fun w => (map_sum ..).trans (.trans (sum_congr rfl fun p _ => by rw [lifted_apply, q]) (sum_evalFst c (deg w)))⟩
    refine ⟨ξ, m, (Submodule.Quotient.mk_eq_zero _).1 ?_, funext fun w => (congrArg (evalMid _) (q _)).trans (by rw [evalMid_gather, Fin.cons_self_tail])⟩
    have mem (w) : lifted ν w ξ ∈ I := by
      obtain ⟨γ, ⟨c⟩⟩ := nonempty_basis X (g' + h)
      convert I.sum_mem (t := univ) fun p _ => I.mul_mem_left (𝔮 (𝔶 (c p))) (Ideal.mem_map_of_mem _ ((chain (coord c p)).1 w)) using 1
      rw [q]
      refine box_deg_induction (deg w) (fun x _ r m => box_deg_induction m (fun y _ z m => ?_)
        fun _ _ a b => by simp only [map_add, add_mul, mul_add, sum_add_distrib, ← a, ← b]) fun _ _ a b => by simp only [map_add, mul_add, sum_add_distrib, ← a, ← b]
      conv_lhs => rw [← sum_coord c m]
      simp only [lTensor_mul, evalSnd_mul, cr]
      simp only [map_sum, map_mul, sum_mul, ring_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    let u (w) : E ⟶ (X.prod X).O.twist (a, h) := ⟨LinearMap.proj w ∘ₗ ν, (M.mem · w)⟩
    refine thicken_eq_zero (p := X.fst X) u (fun m z => M.inj m (funext z)) (Mod.mk_mem _ m) good fun w => (Submodule.Quotient.mk_eq_zero _).2 ?_
    have : (X.snd _).pullLin (u w).hom = (lifted ν w).smulRight ((X.snd (X.prod X)).toPull (X.prod X).A 1) := Map.Pull.ext _ fun m =>
      (congrArg _ (mul_one (ν m w)).symm).trans ((((X.snd _).toPull (X.prod X).A).map_smulₛₗ (ν m w) 1).trans (congrArg (· • _) (Eq.symm ((X.snd _).descLin_toPull ..))))
    exact Set.mem_of_eq_of_mem (LinearMap.congr_fun this ξ) (Submodule.smul_mem_smul (N := ⊤) (n := (X.snd (X.prod X)).toPull (X.prod X).A 1) (mem w) trivial)
  · rintro ⟨ξ, m, null, rfl⟩ φ
    simp only [M.gather_spread m]
    refine ⟨fun w => ?_, pull_induction m (fun x _ m hm => ?_) fun _ _ a b => by simpa only [map_add] using! a.add b⟩
    · have mem : lifted ν w ξ ∈ I := I.mul_top.le (Submodule.smul_top_le_comap_smul_top I (lifted ν w) null)
      let ε : (X.prod (X.prod X)).A →ₗ[k] (X.prod X).A := (evalSnd (X := X) φ).lTensor X.A
      have ε_mul (x r) : ε (𝔮 r * 𝔭 x) = 𝔶 (evalSnd φ r) * 𝔵 x := lTensor_mul ..
      have lin (r z) : ε ((cross (X.fst X)).ring r * z) = r * ε z := by
        refine box_induction (fun x y => box_induction (fun c s => ?_) (fun _ _ a b => by simp only [mul_add, map_add, a, b]) z)
          (fun _ _ a b => by simp only [add_mul, map_add, a, b]) r
        have := evalSnd_smul φ y 1 s
        rw [map_one, one_mul, LinearMap.mulLeft_one, LinearMap.comp_id] at this
        rw [cr, mul_mul_mul_comm, ← map_mul, ← map_mul, ε_mul, ε_mul, this, map_mul, map_mul, mul_mul_mul_comm]
      suffices ∀ z, ε (lifted ν w ξ * z) ∈ e.thick (t (l + 1)) from mul_one (lifted ν w ξ) ▸ this 1
      exact Submodule.span_induction (Set.forall_mem_image.2 fun r m z => lin r z ▸ Ideal.mul_mem_right _ _ m) (fun _ => by rw [zero_mul, map_zero]; exact zero_mem _)
        (fun _ _ _ _ a b z => by rw [add_mul, map_add]; exact add_mem (a z) (b z)) (fun c _ _ a z => by rw [smul_mul_assoc, ← mul_smul_comm]; exact a _) mem
    · rw [funext fun w => show evalFst φ (lifted ν w (𝔭 x • (X.snd _).toPull E m)) = algebraMap k _ (φ x) * ν m w by rw [lifted_apply, evalFst_mul, Algebra.smul_def]]
      exact ((M.iff (g := (a, g')) ha hg (M.mem hm)).2 ⟨m, hm, rfl⟩).smul _

end GaussianVarieties.Jets
