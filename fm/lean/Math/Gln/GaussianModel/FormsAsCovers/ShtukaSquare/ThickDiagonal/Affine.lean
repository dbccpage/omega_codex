import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Generic
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Filtration

noncomputable section
namespace FormsAsCovers.Blur.Diagonal.Square
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology
open QuaternionForms hiding red ulim len
open Grand.Variety (late)
open scoped ENNReal Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {A : Set (Label n)} {θ ε t₁ : ℝ} {D E : ℝ × ℝ} {f g : S.R}

variable (S) in
def HasRoots : Prop := ∀ {k : ℕ}, k ≠ 0 → ∀ D, UltraPower.map late (S.root k) (S.theta D) = S.theta ((k : ℝ)⁻¹ • D)

@[simp] theorem theta_zero : S.theta 0 = 1 := by simp [theta]
@[simp] theorem smul_theta (γ : 𝔖) : γ • S.theta D = S.theta D := by simp only [theta, smul_mul', ← map_smul, S.Θ_scalar]
theorem theta_poly (D) : S.theta D ∈ S.poly := S.poly.mul_mem (Pair.fst_mem _) (Pair.snd_mem _)

theorem theta_mul (D E) : S.theta D * S.theta E = S.theta (D + E) := by
  simp only [theta, Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul, map_mul]
  exact (Apart.of_fixed fun γ => by rw [← map_smul, S.Θ_scalar]).comm.mul_mul_mul_comm ..

variable (S) in
def twist (D : ℝ × ℝ) : S.R →+ S.R := .mulLeft (S.theta D)

theorem twist_eq : S.twist D f = S.theta D * f := rfl
@[simp] theorem twist_zero : S.twist 0 f = f := by simp [twist_eq]
@[simp] theorem twist_twist : S.twist D (S.twist E f) = S.twist (D + E) f := by simp only [twist_eq, ← mul_assoc, theta_mul]
@[simp] theorem twist_mul : S.twist D f * g = S.twist D (f * g) := mul_assoc ..
@[simp] theorem mul_twist : f * S.twist D g = S.twist D (f * g) := ((theta_comm D f).left_comm g).symm
@[simp] theorem smul_twist (γ : 𝔖) : γ • S.twist D f = S.twist D (γ • f) := by simp [twist_eq]
theorem twist_apart (h : f ⫫ g) : S.twist D f ⫫ S.twist E g := ((h.of fun _ e => by simp [e]).symm.of fun _ e => by simp [e]).symm

@[simp] theorem nearly_twist : S.Nearly A θ ε (S.twist D f) ↔ S.Nearly A θ ε f :=
  ⟨fun h => by simpa [← twist_eq] using h.mul_left (theta_poly (-D)), (·.mul_left (theta_poly D))⟩

theorem im_twist : S.im (S.twist D f) E = (S.im f E).map (S.act (S.theta D)) := im_mul ..

theorem len_theta (D X Y) : S.G (Submodule.map (S.act (S.theta D)) X) (Submodule.map (S.act (S.theta D)) Y) = S.G X Y :=
  S.G.map_eq (fun _ _ e => by simpa [← mul_smul, theta_mul] using congrArg (S.theta (-D) • ·) e) ..

variable (roots : S.HasRoots)

@[reducible] def affine : Square L n := { S with
  sec D := (S.sec D).comap (S.twist D)
  one_mem := by simpa using S.one_mem
  mul_mem x y := by simpa [add_comm] using S.mul_mem x y
  copy_mem γ _ _ m := by simpa using S.copy_mem γ m
  lim_mem {D s} m := by
    filter_upwards [S.lim_mem m, Model.along_mul (fun _ => S.theta D) s, Model.along_const (S.theta D)] with κ m x y
    rw [y] at x; exact Set.mem_of_eq_of_mem (s := S.sec D) x.symm m
  poly_mem {D s} m := by simpa [← twist_eq] using S.poly.mul_mem (theta_poly (-D)) (S.poly_mem m)
  root_mem ne m := by simpa [twist_eq, roots ne] using S.root_mem ne m
  Θ := 1
  Θ_scalar _ _ := smul_one _
  Θ_mem {t} p := by simpa [twist_eq] using ⟨(IsDenom.theta (D := (t, 0)) ⟨p, le_rfl⟩).mem, (IsDenom.theta (D := (0, t)) ⟨le_rfl, p⟩).mem⟩
  Γ D := S.im (S.theta (-D)) D
  smul_mem := by rintro D E s _ m ⟨ξ, x, rfl⟩; exact ⟨_, S.smul_mem m x, by simp [← mul_smul, ← (theta_comm _ s).eq, ← twist_eq]⟩
  finite D := by simpa [im] using (len_theta (-D) (S.Γ D) ⊥).trans_ne (S.finite D)
  len_eq {a b} p q := by simpa [im] using (len_theta (-(a, b)) (S.Γ _) ⊥).trans (S.len_eq p q) }

local notation "S'" => affine roots

@[simp] theorem mem_affine : f ∈ (S').sec D ↔ S.twist D f ∈ S.sec D := .rfl
@[simp] theorem mem_affine_eqns : f ∈ (S').eqns A θ D ↔ S.twist D f ∈ S.eqns A θ D := and_congr_right' (nearly_twist (S := S)).symm
theorem affine_im : (S').im f E = S.im (S.twist (-E) f) E := by rw [twist_eq, (theta_comm _ f).eq, im_mul (S := S)]; rfl

theorem affine_im_sub (T) : (S').im f (T - D) = (S.im (S.twist D f) (T - D)).map (S.act (S.theta (-T))) := by rw [affine_im, ← im_twist, twist_twist]; congr 3; abel

theorem affine_eqns : (S').eqns A θ D = S.twist (-D) '' S.eqns A θ D :=
  Set.ext fun f => (mem_affine_eqns roots).trans ⟨fun m => ⟨_, m, by simp⟩, by rintro ⟨f, m, rfl⟩; simpa⟩

theorem size_twist (F) : S.size (S.twist D '' F) E = S.size F E := by
  rw [size, size, ← len_theta D (⨆ f ∈ F, _)]; simp only [iSup_image, im_twist, Submodule.map_iSup, Submodule.map_bot]

theorem affine_size (F : Set S.R) : (S').size F E = S.size F E := by rw [← size_twist (S := S) (D := -E) F]; simp only [size, affine_im, iSup_image]

theorem twist_image_mul (F F' : Set S.R) : S.twist D '' F * S.twist E '' F' = S.twist (E + D) '' (F * F') := by
  simp only [← Set.image2_mul, Set.image_image2, Set.image2_image_left, Set.image2_image_right, twist_mul, mul_twist, twist_twist]

theorem HasSwaps.affine (h : S.HasSwaps) : (S').HasSwaps := by simpa only [HasSwaps, AddSubgroup.mem_comap, twist_zero] using h

theorem affine_Γ (T) : (S').Γ T = (S.Γ T).map (S.act (S.theta (-T))) := rfl

theorem HasScalars.affine (h : S.HasScalars) : (S').HasScalars := fun D p a pa b pb =>
  S.G.zero_trans ((len_theta ..).trans (h D p a pa b pb)) <| S.G.eq_zero <| by
    simp only [Submodule.map_iSup]
    refine iSup₂_le fun s m => le_iSup₂_of_le (S.twist (-D) s) ⟨by simpa using m.1, fun f => (theta_comm _ f).mul_left (m.2 f)⟩ ?_
    rw [affine_im, ← im_twist, twist_twist, neg_add_rev]

theorem IsDenom.affine : S.IsDenom D f → (S').IsDenom D (S.twist (-D) f)
  | ⟨m, τ, p, e⟩ => ⟨by simpa, S.twist D τ, S.poly.mul_mem (theta_poly D) p, by simpa⟩

theorem HasDegreeHalving.affine : S.HasDegreeHalving A → (S').HasDegreeHalving A
  | ⟨N, pos, Z, fin, gen, D, l, E, σ, s₀, comm, d, d₀, trade⟩ => ⟨N, pos, _, fin.image (S.twist (-(N, 0))), fun a b p q => by
      refine .trans ?_ ((len_theta (-(a + N + 1 / 4 * N, b)) ..).trans (gen a b p q))
      rw [show (S').theta (1 / 4 * N, 0) = 1 by simp [theta], ← mul_one (S.theta (1 / 4 * N, 0)), ← twist_eq]
      simp only [iSup_image, affine_im, twist_twist, ← neg_add, Prod.mk_add_mk, add_zero, ← im_twist, Submodule.map_iSup, add_right_comm a N]
      congr 4; ext <;> dsimp <;> ring,
    D, l, E, _, S.twist _ s₀, fun f => (theta_comm (S := S) _ f).mul_left (comm f), d.affine roots, d₀.affine roots, Set.forall_mem_image.2 fun s m =>
      let ⟨x, b, y, z⟩ := trade s m
      ⟨(mem_affine roots).2 (by rwa [twist_twist, add_neg_cancel, twist_zero]), S.twist (-D) b, by simpa, by
        convert (nearly_twist (D := -(E + (N, 0)))).2 z using 1
        simp only [map_sub, twist_mul (S := S), mul_twist (S := S), twist_twist]; congr 3 <;> abel⟩⟩

theorem Grows.affine (h : S.Grows) : (S').Grows := fun {ι _ f D w b b'} t m l p q => by
  have e (T) : S.G (⨆ j, (S').im (f j) (T - D j)) ⊥ = S.G (⨆ j, S.im (S.twist (D j) (f j)) (T - D j)) ⊥ := by
    rw [← len_theta (-T) (⨆ j, S.im _ _)]; simp only [affine_im_sub, Submodule.map_iSup, Submodule.map_bot]
  simpa only [e] using h t m l p q

theorem norm_twist : ‖S.twist D f‖ = ‖f‖ :=
  (rank_mul_le_right ..).antisymm (by simpa [← twist_eq] using rank_mul_le_right (S.theta (-D)) (S.twist D f))

theorem Solves.affine (h : S.Solves) : (S').Solves where
  solve {ι _ g D x a b r} p q z l := by
    simp only [affine_im] at l
    obtain ⟨τ, m, rank, c, k, e⟩ := h.solve p q z l
    exact ⟨S.twist (-(a, b)) τ, (mem_affine roots).2 (by rwa [twist_twist, add_neg_cancel, twist_zero]), by rwa [norm_twist], fun j => S.twist (-D j) (c j), by simpa,
      by simpa [mul_twist (S := S)] using e⟩
  rank τ a b p q := by simpa only [affine_im, norm_twist] using h.rank (S.twist (-(a, b)) τ) p q

theorem HasVolumes.affine (h : S.HasVolumes A) : (S').HasVolumes A := by
  classical
  have ne {D} : (∃ f ∈ (S').eqns A 1 D, f ≠ 0) → ∃ f ∈ S.eqns A 1 D, f ≠ 0 := fun ⟨f, m, ne⟩ =>
    ⟨_, (mem_affine_eqns roots).1 m, by rwa [← norm_ne_zero_iff, norm_twist, norm_ne_zero_iff]⟩
  refine ⟨fun x l => ?_, fun x p q a b => ?_, fun {D D' θ δ δ' a b F B} pθ pδ le pa pb gens row apart long => ?_⟩
  · simpa only [affine_size, affine_eqns, twist_image_mul, size_twist] using h.form (ne x) l
  · simpa only [affine_size, affine_eqns, twist_image_mul, size_twist] using h.self (ne x) p q a b
  have back (D) (F : Finset S.R) : ∃ F' : Finset S.R, F'.image (S.twist (-D)) = F := ⟨F.image (S.twist D), by simp [Finset.image_image, Function.comp_def]⟩
  obtain ⟨F, rfl⟩ := back D F; obtain ⟨B, rfl⟩ := back D' B
  simp only [Finset.coe_image, affine_size, affine_eqns, twist_image_mul, ← Set.image_union, size_twist] at long ⊢
  refine h.bogomolov pθ pδ le pa pb (fun f m => by simpa using (mem_affine_eqns roots).1 (gens (Finset.mem_image_of_mem _ m))) (fun f m => by simpa using row (Finset.mem_image_of_mem _ m))
    (fun f x g y => by simpa using twist_apart (S := S) (D := D) (E := D') (apart _ (Finset.mem_image_of_mem _ x) _ (Finset.mem_image_of_mem _ y))) fun fr u m => ?_
  generalize ↑B ∪ S.eqns A δ D' = Z at long m
  have sub (k : ℕ) : S.tensorPowerCombinations fr Z k ≤ ((S').tensorPowerCombinations fr (S.twist (-D') '' Z) k).comap (S.twist (k • -D')) := by
    induction k with
    | zero => exact fun _ m => by simpa [tensorPowerCombinations]
    | succ k i =>
      refine (AddSubgroup.closure_le _).2 (Set.mul_subset_iff.2 (Set.forall_mem_image.2 fun x m u l => AddSubgroup.subset_closure ⟨_, ⟨_, ⟨x, m, rfl⟩, rfl⟩, _, i l, ?_⟩))
      rw [show fresh fr k (S.twist (-D') x) = S.twist (-D') (fresh fr k x) from (map_move _ (S.twist (-D')) (by simp) x).symm]
      simp only [twist_mul, mul_twist, twist_twist, succ_nsmul]
  filter_upwards [long fr _ fun k => sub k (m k), shrink_mul (fun k => S.theta (k • -D')) u, Model.along_const (S.theta (-D')),
    along_congr (u := fun k => UltraPower.map late (S.root k) (S.theta (k • -D'))) (u' := fun _ => S.theta (-D'))
      (eventually_ne_zero₂.mono fun k ne => by rw [roots ne, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by simpa)])] with κ near x y z
  exact (nearly_twist (D := -D')).1 (cast (congrArg _ (x.trans (congrArg (· * _) (z.trans y)))) near)

theorem IsSlight.affine {B : Set S.R} : S.IsSlight A θ ε B → (S').IsSlight A θ ε (S.twist D '' B)
  | ⟨b, p, near, row⟩ => ⟨b, p, near, Set.forall_mem_image.2 fun x m => let ⟨q, p, h⟩ := row x m
    ⟨S.twist D q, S.poly.mul_mem (theta_poly D) p, by rw [mul_twist, ← map_sub]; exact (nearly_twist (S := S)).2 h⟩⟩

theorem IsReduced.of_affine (h : (S').IsReduced A t₁) : S.IsReduced A t₁ := Eventually.mono h fun T h ε p => (h ε p).imp fun _ h => ⟨h.1, by
  classical
  intro δ pδ θ pθ one D B F sub slight gens apart t l
  obtain ⟨E, mem, small⟩ := h.2 δ pδ θ pθ one D (B.image (S.twist (-D))) (F.image (S.twist (-(θ • (t₁, T))))) (Finset.forall_mem_image.2 fun _ m => by simpa using sub m)
    (by rw [Finset.coe_image]; exact slight.affine roots) (Finset.forall_mem_image.2 fun _ m => (mem_affine_eqns roots).2 (by simpa [-Prod.smul_mk] using gens m))
    (Finset.forall_mem_image.2 fun f x => Finset.forall_mem_image.2 fun g y => twist_apart (apart f x g y)) t l
  refine ⟨E.image fun e => (e.1, S.twist e.1 e.2), Finset.forall_mem_image.2 fun e m => (mem e m).imp (mem_affine_eqns roots).1 fun ⟨f, x, g, y, k⟩ =>
    ⟨_, (mem_affine_eqns roots).1 x, _, (mem_affine_eqns roots).1 y, by simp [k]⟩, small.mono fun t' => le_trans (le_of_eq ?_)⟩
  rw [← len_theta (-(t, t'))]
  simp only [Finset.iSup_finset_image, affine_im_sub, Submodule.map_iSup, twist_mul, mul_twist, twist_twist, add_neg_cancel_right, add_neg_cancel, twist_zero]⟩

theorem LayersAt.of_affine (h : (S').LayersAt A t₁) : S.LayersAt A t₁ := fun ε p => (h ε p).imp fun _ h => ⟨h.1, h.2.mono fun T h => by
  classical
  intro δ pδ θ pθ one D B F sub slight gens apart t l
  obtain ⟨F', E, next, mem, small⟩ := h δ pδ θ pθ one D (B.image (S.twist (-D))) (F.image (S.twist (-(θ • (t₁, T))))) (Finset.forall_mem_image.2 fun _ m => by simpa using sub m)
    (by rw [Finset.coe_image]; exact slight.affine roots) (Finset.forall_mem_image.2 fun _ m => (mem_affine_eqns roots).2 (by simpa [-Prod.smul_mk] using gens m))
    (Finset.forall_mem_image.2 fun f x => Finset.forall_mem_image.2 fun g y => twist_apart (apart f x g y)) t l
  refine ⟨F'.image (S.twist ((θ + δ) • (t₁, T))), E.image fun e => (e.1, S.twist e.1 e.2), Finset.forall_mem_image.2 fun _ m => (mem_affine_eqns roots).1 (next m),
    Finset.forall_mem_image.2 fun e m => (mem_affine_eqns roots).1 (mem e m), small.mono fun t' => le_trans (le_of_eq ?_)⟩
  rw [← len_theta (-(t, t'))]
  simp only [Finset.iSup_finset_image, affine_im_sub, Submodule.map_sup, Submodule.map_iSup, twist_mul, mul_twist, twist_twist, add_neg_cancel_right, add_neg_cancel, twist_zero]⟩

end FormsAsCovers.Blur.Diagonal.Square
