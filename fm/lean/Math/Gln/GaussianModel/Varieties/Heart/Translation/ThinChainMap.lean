import Gln.GaussianModel.Varieties.Heart.Translation.TranslatedBundle

noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound RamanujanBound.Variety GaussianCohomology Jets Submodule MulOpposite Matrix GaussianFoundations.Laurent Marked
open Fintype (card)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R N V W U ι κ μ : Type} [OpField R] [Algebra Qbar R] [Fintype N] [DecidableEq N] [Fintype ι] [Fintype κ]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U] {ht : N → ℕ} {θ : X.A →ₐ[Qbar] Matrix N N X.A}

omit [Algebra Qbar R] in
theorem exists_split [Module.Projective R W] {A B : Submodule R W} [Module.Finite R A] [Module.Finite R B] {k : ℕ} (h : exc A B ≤ k) :
    ∃ v : Fin k → W, ∀ w ∈ A, ∃ c : Fin k → R, w - ∑ i, c i • v i ∈ B := by
  obtain ⟨f, inj⟩ := exists_injective_of_realDim_le (R := R) (M := A.map B.mkQ) (N := Fin k → R) (by simpa [← excess_eq_realDim_map_mkQ])
  obtain ⟨g, inv⟩ := exists_leftInverse f inj
  obtain ⟨u, w⟩ := Module.projective_lifting_property B.mkQ (Submodule.subtype _ ∘ₗ g) B.mkQ_surjective
  refine ⟨fun i => u fun j => if i = j then 1 else 0, fun v m => ⟨f ⟨_, mem_map_of_mem m⟩, (Submodule.Quotient.eq _).1 ?_⟩⟩
  rw [← u.pi_apply_eq_sum_univ]
  exact ((LinearMap.congr_fun w _).trans congr(($inv ⟨_, mem_map_of_mem m⟩).1)).symm

omit [Algebra Qbar R] in
theorem excess_anti_of_mem {A B B' : Submodule R V} [FinDim R A] (h : ∀ v ∈ A, v ∈ B → v ∈ B') : exc A B' ≤ exc A B :=
  sub_le_sub_left (realModuleDim_mono (A := A ⊓ B) (B := A ⊓ B') fun v m => ⟨m.1, h v m.1 m.2⟩) _

def blocks {A : Type} (m : Matrix ι κ (Matrix N N A)) : Matrix (ι × N) (κ × N) A := of fun i j => m i.1 j.1 i.2 j.2

theorem blocks_mul {A : Type} [Ring A] (m : Matrix μ κ (Matrix N N A)) (n : Matrix κ ι (Matrix N N A)) : blocks (m * n) = blocks m * blocks n := by
  ext; simp [blocks, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

variable (θ) in
def moved (m : Matrix ι κ (Forms X R)) := blocks (m.map (lifted R θ))

theorem moved_mul (m : Matrix μ κ (Forms X R)) (n : Matrix κ ι (Forms X R)) : moved θ (m * n) = moved θ m * moved θ n := by simp only [moved, Matrix.map_mul, blocks_mul]

def Mixed (a : ι → X.G) (b : κ → X.G) (m : Matrix ι κ (Forms X R)) : Prop := ∀ i j, m i j ∈ forms X R (b j - a i)

theorem Mixed.mul {a b b' c} {m : Matrix μ κ (Forms X R)} {n : Matrix κ ι (Forms X R)} (p : Mixed a b m) (q : Mixed b' c n) {a' c'}
    (w : ∀ i k j, b k - a i + (c j - b' k) = c' j - a' i := by intros; (try dsimp only); module) : Mixed a' c' (m * n) := fun _ _ => sum_mem fun _ _ => forms_mul (p ..) (q ..) (w ..)

variable (X R) in
structure Cochains where
  V : ℕ → Idx
  tw (q) : V q → X.G
  d (q : ℕ) : Matrix (V q) (V (q + 1)) (Forms X R)
  mixed (q) : Mixed (tw q) (tw (q + 1)) (d q)
  d_d (q) : d q * d (q + 1) = 0

variable (R V ι N) in
abbrev flat : (ι → N → V) ≃ₗ[R] ι × N → V := (LinearEquiv.curry R V ι N).symm

theorem flat_mat (x : Probe (formed X R) R V) (h : Moves ht θ) (m : Matrix ι κ _) (v) : flat R N V κ ((x.move h).mat m v) = x.mat (moved θ m) (flat R N V ι v) :=
  funext (by simp [Probe.mat_apply, Probe.move_act, moved, blocks, Fintype.sum_prod_type])

namespace Cochains
variable (C : Cochains X R) (x : Probe (formed X R) R V) (h : Moves ht θ) (q : ℕ) (g : X.G)

abbrev move : Cochains X R := ⟨fun q => ⟨C.V q × N⟩, fun q i => C.tw q i.1 + ht i.2 • e.step, (moved θ <| C.d ·), fun q _ _ => h.lifted_mem (C.mixed q ..) ..,
  fun q => by rw [← moved_mul, C.d_d]; ext; simp [moved, blocks]⟩

abbrev all : Submodule R (C.V q → V) := .pi .univ fun i => x.deg (g + C.tw q i)

abbrev cycles := C.all x q g ⊓ (x.mat (C.d q)).ker

def hom : ℝ := exc (C.cycles (.self X R) (q + 1) g) ((C.all (.self X R) q g).map ((Probe.self X R).mat (C.d q)))

variable {x q g}

theorem _root_.GaussianVarieties.Heart.Mixed.mem {a b} {m : Matrix ι κ _} (p : Mixed a b m) {v : ι → V} (k : v ∈ Submodule.pi .univ fun i => x.deg (g + a i)) (j) : x.mat m v j ∈ x.deg (g + b j) := by
  rw [x.mat_apply]; exact sum_mem fun i _ => x.mem (by simpa using p i j) (k i trivial)

theorem le_cycles : (C.all x q g).map (x.mat (C.d q)) ≤ C.cycles x (q + 1) g :=
  map_le_iff_le_comap.2 fun _ m => ⟨fun j _ => (C.mixed q).mem m j, by simp [← x.mat_mul, C.d_d]⟩

theorem flat_all {v} : flat R N V _ v ∈ (C.move h).all x q g ↔ v ∈ C.all (x.move h) q g := by simp [Probe.move_deg, add_assoc]

theorem flat_cycles {v} : flat R N V _ v ∈ (C.move h).cycles x q g ↔ v ∈ C.cycles (x.move h) q g :=
  and_congr (C.flat_all h) (by simp only [SetLike.mem_coe, LinearMap.mem_ker, ← flat_mat x h, LinearEquiv.map_eq_zero_iff])

theorem hom_move : (C.move h).hom q g ≤ ∑ i, C.hom q (g + ht i • e.step) := by
  have ker (q) : rdim R ((C.move h).cycles (.self X R) q g) ≤ ∑ i, rdim R (C.cycles (.self X R) q (g + ht i • e.step)) :=
    let c (q) (i : N) := LinearMap.funLeft R (Forms X R) fun a : C.V q => (a, i)
    (Leads.ker (c := c q) (c' := c (q + 1)) (A := (C.move h).all (.self X R) q g) (B := fun i => C.all (.self X R) q (g + ht i • e.step))
      (fun _ m i _ a t => (congrArg (forms X R) (by dsimp only; abel)).le (m (a, i) t)) (f := (Probe.self X R).mat ((C.move h).d q))
      (f₀ := (Probe.self X R).mat (C.d q)) fun v i z =>
        .trans (congrArg (c _ i) (flat_mat _ h (C.d q) (Function.curry v)).symm) ((Probe.self X R).tri_move h _ _ i z)).rdim_le_sum_of_leads fun _ z => funext fun p => congrFun (z p.2) p.1
  have eq (C : Cochains X R) (g) : C.hom q g = rdim R (C.cycles (.self X R) (q + 1) g) + rdim R (C.cycles (.self X R) q g) - ∑ i, rdim R (forms X R (g + C.tw q i)) := by
    rw [hom, excess_of_ge₃ C.le_cycles, ← rdim_submodule_pi_eq_sum, ← show _ = rdim R (Submodule.pi .univ fun i => forms X R (g + C.tw q i)) from
      realModuleDim_inf_ker_add_map ((Probe.self X R).mat (C.d q)) (C.all (.self X R) q g)]; ring
  simp only [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  refine sub_le_sub (add_le_add (ker _) (ker _)) (le_of_eq (.trans ?_ (Fintype.sum_prod_type_right _).symm))
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg (rdim R <| forms X R ·) (by abel)

end Cochains

variable {Φ : Fields e} {t : S.ι → ℕ}

structure Budget (R : Type) [OpField R] [Algebra Qbar R] (Φ : Fields e) (t : S.ι → ℕ) where
  g : ℕ → X.G
  M : ℕ
  D : ℝ
  card_le : card (boundedMultiIndices t) ≤ D
  dim_le (q : ℕ) : rdim R (forms X R (g q + (M • (Φ.γ + 2) • e.step - g (q + 1)))) ≤ D

abbrev Budget.z (P : Budget R Φ t) (q : ℕ) := P.M • (Φ.γ + 2) • e.step - P.g q

structure Thin (P : Budget R Φ t) (m : ℕ) (B : ℝ) (C C' : Cochains X R) (s : X.G) (ψ : ∀ q, Matrix (C.V q) (C'.V q) (Forms X R)) : Prop where
  one : 1 ≤ B
  mixed (q : ℕ) : Mixed (C.tw q) (s + C'.tw q ·) (ψ q)
  comm (q : ℕ) : C.d q * ψ (q + 1) = ψ q * C'.d q
  room (q : ℕ) (i : C.V q) : ∃ k, reach t ≤ k ∧ k + m * (Φ.γ * reach t) ≤ P.M ∧ P.g q + C.tw q i = k • e.step
  hom : ∀ q < m, ∀ k ≤ m * (P.M * (Φ.γ + 2) + Φ.γ * reach t), C'.hom q (P.g (q + 1) + s + k • e.step) ≤ B * P.D
  thin : ∃ (Z : Idx) (π : Matrix (C.V (m + 1)) Z (Forms X R)) (i : Matrix Z (C'.V (m + 1)) (Forms X R)),
    card Z ≤ B ∧ Mixed (C.tw (m + 1)) (fun _ => P.z (m + 1)) π ∧ ψ (m + 1) = π * i

variable {P : Budget R Φ t} {m : ℕ} {B η : ℝ} {C C' : Cochains X R} {s b : X.G} {ψ : ∀ q, Matrix (C.V q) (C'.V q) (Forms X R)}

theorem Thin.sections (h : Thin P (m + 1) B C C' s ψ) (J : Matrix ι (C.V (m + 1)) (Forms X R)) (k : Mixed (fun _ => -P.g (m + 1)) (C.tw _) J) :
    ∃ (H : Matrix ι (C'.V m) (Forms X R)) (c : Matrix ι (Fin ⌈2 * (B * P.D)⌉₊) R) (v : Matrix (Fin ⌈2 * (B * P.D)⌉₊) (C'.V (m + 1)) (Forms X R)),
      Mixed (fun _ => -P.g (m + 1)) (s + C'.tw m ·) H ∧ J * ψ (m + 1) - c.map (· ⊗ₜ[Qbar] (1 : X.A)) * v = H * C'.d m := by
  obtain ⟨Z, π, i, small, deg, thin⟩ := h.thin
  obtain ⟨v, w⟩ := exists_split (A := (C.all (.self X R) _ (P.g (m + 1))).map ((Probe.self X R).mat (ψ (m + 1))))
      (B := (C'.all (.self X R) m (P.g (m + 1) + s)).map ((Probe.self X R).mat (C'.d m))) (k := ⌈2 * (B * P.D)⌉₊) <| by
    grw [← Nat.le_ceil, excess_triangle₅ (C'.cycles (.self X R) _ (P.g (m + 1) + s)), two_mul]
    refine add_le_add (excess_map_eq_excess_comap.trans_le ?_) (by simpa only [zero_smul, add_zero] using! h.hom m (by simp) 0 (by simp))
    refine le_trans (b := exc (C.all (.self X R) _ (P.g (m + 1))) ((Probe.self X R).mat (C.d _ * π)).ker) (excess_anti_of_mem fun v m z => ⟨fun j _ => ?_, ?_⟩) ?_
    · simpa only [add_assoc] using! (h.mixed _).mem m j
    · rw [LinearMap.mem_ker] at z
      change _ = _
      rw [← Probe.mat_mul, ← h.comm, thin, ← Matrix.mul_assoc, Probe.mat_mul]
      exact (congrArg _ z).trans (map_zero _)
    refine exc_ker_eq_rdim_map.trans_le ((realModuleDim_mono (B := rows Z (forms X R (P.g (m + 1) + P.z (m + 2)))) (map_le_iff_le_comap.2 fun v k j _ => ?_)).trans ?_)
    · exact Mixed.mem (b := fun _ => P.z (m + 2)) ((C.mixed _).mul deg) k j
    · rw [rdim_submodule_pi_eq_sum]; simpa using mul_le_mul small (P.dim_le _) realModuleDim_nonneg (zero_le_one.trans h.one)
  choose c H mem e using fun i => w _ ⟨J i, fun j _ => by simpa [add_comm] using k i j, rfl⟩
  refine ⟨of H, of c, of v, fun i j => (congrArg (forms X R) (by module)).le (mem i j trivial), Matrix.ext fun i j => ?_⟩
  have smul (c : R) (f : Forms X R) : c ⊗ₜ 1 * f = c • f := by rw [← smul_one_mul c f]; exact congrArg (· ⊗ₜ _ * f) (mul_one c).symm
  simpa [Probe.mat_apply, Matrix.mul_apply, smul] using! (congrFun (e i) j).symm

theorem Thin.step (T : Move Φ t) (h : Thin P (m + 1) B C C' s ψ) (n : ℕ) : ∃ (χ : ∀ q, Matrix (C.V q × boundedMultiIndices t) (C'.V q × boundedMultiIndices t) (Forms X R))
    (H : Matrix (C.V 1 × boundedMultiIndices t) (C'.V 0 × boundedMultiIndices t) (Forms X R)),
    Thin P m (3 * P.D * B) (C.move T.moves') (C'.move T.moves') (s + P.M • (Φ.γ + 2) • e.step) χ ∧
    moved T.θ ((ψ 0).map (· * 1 ⊗ₜ (Φ.F ^ (n + P.M)))) = (χ 0 + moved T.θ (C.d 0) * H).map (· * 1 ⊗ₜ (Φ.F ^ n)) := by
  obtain ⟨U, unit, comm, deg⟩ := T.unit (n + P.M)
  choose k low high room using h.room
  choose c mem gen using fun i α => T.thin (low (m + 1) i) (le_of_add_le_left (high _ i)) (g := -(Φ.ht t α • e.step)) (z := U α) (by simpa [neg_add_eq_sub] using deg α)
  let u : Matrix _ _ (Forms X R) := (Φ.F ^ P.M • U).map (1 ⊗ₜ ·)
  have cu (f) : Commute u (lifted R T.θ f) := f.inductionOn (fun c a => Matrix.ext fun i j => by
    simpa [u, mul_apply, TensorProduct.tmul_sum, -Algebra.smul_mul_assoc, -Algebra.mul_smul_comm] using congr(c ⊗ₜ[Qbar] $((comm a).smul_left (Φ.F ^ P.M)) i j))
    fun _ _ => by rw [map_add]; exact .add_right
  let D (q) := blocks (.diagonal fun _ : C.V q => u)
  have Dd (q) : moved T.θ (C.d q) * D (q + 1) = D q * moved T.θ (C.d q) := by simp only [D, moved, ← blocks_mul]; congr 1; ext : 2; simp [(cu _).eq]
  have Dm (q) : Mixed ((C.move T.moves').tw q) (P.M • (Φ.γ + 2) • e.step + (C.move T.moves').tw q ·) (D q) := fun ⟨i, α⟩ ⟨j, β⟩ => by
    obtain rfl | n := eq_or_ne i j
    · simpa [D, blocks, u] using forms_tmul (1 : R) (X.O.smul_mem' (SetLike.pow_mem_graded P.M Φ.F_mem) (deg α β)
        (l := P.M • (Φ.γ + 2) • e.step + (C.tw q i + Φ.ht t β • e.step) - (C.tw q i + Φ.ht t α • e.step)))
    · simp [D, blocks, n]
  let J : Matrix (C.V (m + 1) × boundedMultiIndices t) _ (Forms X R) := of fun p j => if p.1 = j then 1 ⊗ₜ Φ.basic (k _ p.1) p.2 else 0
  let E : Matrix (C.V (m + 1) × boundedMultiIndices t) (C.V (m + 1) × boundedMultiIndices t) (Forms X R) := of fun p q => if p.1 = q.1 then 1 ⊗ₜ c p.1 p.2 q.2 else 0
  have Em : Mixed ((C.move T.moves').tw _) (fun _ => P.M • (Φ.γ + 2) • e.step - P.g (m + 1)) E := fun p q => by
    simp only [E, of_apply]; split; swap; exact zero_mem _
    convert forms_tmul (1 : R) (mem p.1 p.2 q.2) using 2; rw [← room]; module
  let first {ι κ : Type} (m : Matrix ι κ (Forms X R)) := (moved T.θ m).submatrix (·, T.o) id
  have EJ : E * first J = D _ := Matrix.ext fun ⟨i, α⟩ ⟨j, β⟩ => by
    obtain rfl | n := eq_or_ne i j
    · simpa [E, J, D, u, first, moved, blocks, Matrix.mul_apply (k := (i, β)), Fintype.sum_prod_type_right, TensorProduct.tmul_sum, algebraMap_eq_diagonal] using congr((1 : R) ⊗ₜ[Qbar] $(gen i α) β)
    · simp [E, J, D, first, moved, blocks, mul_apply, Fintype.sum_prod_type_right, n]
  obtain ⟨H, a, v, Hm, split⟩ := h.sections J fun p j => by
    simp only [J, of_apply]; split_ifs with w; swap; exact zero_mem _
    rw [← w, sub_neg_eq_add, add_comm, room]; exact forms_tmul _ (Φ.basic_mem ((order_le p.2.2).trans (low ..)))
  obtain ⟨G, top, zero, Gm⟩ : ∃ G : ∀ q, Matrix (C.V (q + 1) × boundedMultiIndices t) (C'.V q × boundedMultiIndices t) (Forms X R), G m = E * first H ∧ G (m + 1) = 0 ∧
      ∀ q, Mixed ((C.move T.moves').tw (q + 1)) (s + P.M • (Φ.γ + 2) • e.step + (C'.move T.moves').tw q ·) (G q) := by
    refine ⟨Pi.single m (E * first H), by simp, by simp, fun q => ?_⟩
    obtain rfl | n := eq_or_ne q m; swap; simp [n, Mixed]
    rw [Pi.single_eq_same]
    exact fun _ j => sum_mem fun i _ => forms_mul (Em ..) (T.moves'.lifted_mem (Hm i j.1) T.o j.2) (by rw [T.ht_o]; module)
  have one : 1 ≤ P.D := le_trans (mod_cast Fintype.card_pos_iff.2 ⟨T.o⟩) P.card_le
  have tall α : Φ.ht t α ≤ Φ.γ * reach t := Nat.mul_le_mul_left _ (order_le α.2)
  have := h.one
  let G' (q) : Matrix (C.V q × boundedMultiIndices t) (C'.V q × boundedMultiIndices t) (Forms X R) := q.casesOn 0 fun q => G q * moved T.θ (C'.d q)
  refine ⟨fun q => D q * moved T.θ (ψ q) - G' q - moved T.θ (C.d q) * G q, G 0, ⟨by nlinarith, fun q i j => sub_mem (sub_mem ?_ ?_) ?_, fun q => ?_,
    fun q i => ⟨k q i.1 + Φ.ht t i.2, le_add_right (low ..), by linarith [high q i.1, tall i.2], by rw [add_smul, ← room, add_assoc]⟩, fun q l j le => ?_,
    ⟨Fin _⟩, E * a.map (· ⊗ₜ[Qbar] (1 : X.A)), first v, ?_, ?_, ?_⟩, ?_⟩
  · exact sum_mem fun k _ => forms_mul (Dm q i k) (T.moves'.lifted_mem (h.mixed q k.1 j.1) k.2 j.2)
  · obtain _ | q := q
    exacts [zero_mem _, sum_mem fun _ _ => forms_mul (Gm ..) ((C'.move T.moves').mixed q ..)]
  · exact sum_mem fun _ _ => forms_mul ((C.move T.moves').mixed q ..) (Gm ..)
  · have p : moved T.θ (C.d q) * moved T.θ (C.d (q + 1)) = 0 := (C.move T.moves').d_d q
    have z : G' q * moved T.θ (C'.d q) = 0 := q.casesOn (Matrix.zero_mul _) fun q => (Matrix.mul_assoc ..).trans ((congrArg _ ((C'.move T.moves').d_d q)).trans (Matrix.mul_zero _))
    simp only [Matrix.mul_sub, Matrix.sub_mul, z, show G' (q + 1) = G q * moved T.θ (C'.d q) from rfl, ← Matrix.mul_assoc, p, Dd, Matrix.zero_mul, sub_zero]
    rw [Matrix.mul_assoc (D q), Matrix.mul_assoc (D q), ← moved_mul, ← moved_mul, h.comm]
  · refine (C'.hom_move _).trans ((Finset.sum_le_card_nsmul _ _ (B * P.D) fun α _ => ?_).trans ?_)
    · convert h.hom q (by omega) (P.M * (Φ.γ + 2) + j + Φ.ht t α) (by linarith [tall α]) using 2; module
    rw [nsmul_eq_mul, Finset.card_univ]; grw [P.card_le]; nlinarith [mul_pos (mul_pos (one_pos.trans_le one) (one_pos.trans_le one)) (one_pos.trans_le this)]
  · exact (congrArg Nat.cast (Fintype.card_fin _)).trans_le ((Nat.ceil_lt_add_one (by positivity)).le.trans (by nlinarith))
  · exact fun _ _ => sum_mem fun _ _ => forms_mul (Em ..) (forms_tmul _ X.one_mem)
  · have w : first (J * ψ _ - a.map (· ⊗ₜ[Qbar] (1 : X.A)) * v) = first (J * ψ _) - a.map (· ⊗ₜ[Qbar] (1 : X.A)) * first v := by
      ext; simp [first, moved, blocks, mul_apply, Matrix.sum_apply, one_apply, TensorProduct.tmul_ite]
    have mul {ι κ μ : Type} [Fintype κ] [Fintype μ] (m : Matrix ι κ (Forms X R)) (n : Matrix κ μ (Forms X R)) : first (m * n) = first m * moved T.θ n :=
      congrArg (submatrix · (·, T.o) id) (moved_mul m n)
    replace w : first H * moved T.θ (C'.d m) = first J * moved T.θ (ψ (m + 1)) - a.map (· ⊗ₜ[Qbar] (1 : X.A)) * first v :=
      (mul ..).symm.trans ((congrArg first split).symm.trans (w.trans (congrArg (· - _) (mul J _))))
    simp only [show G' (m + 1) = G m * moved T.θ (C'.d m) from rfl, zero, top, Matrix.mul_zero, sub_zero, ← EJ, Matrix.mul_assoc, w, Matrix.mul_sub, sub_sub_cancel]
  rw [sub_add_cancel, show G' 0 = 0 from rfl, sub_zero]
  simp only [D, moved, ← blocks_mul]
  refine Matrix.ext fun i j => ?_
  simp only [blocks, of_apply, Matrix.map_apply, diagonal_mul, (cu _).eq, map_mul (lifted R T.θ)]
  simp only [mul_apply, Finset.sum_mul, u, lifted_tmul, unit, mul_assoc, Matrix.map_apply, Algebra.TensorProduct.tmul_mul_tmul, Matrix.smul_apply, smul_eq_mul, mul_one]
  congr! 3; ring

end GaussianVarieties.Heart
