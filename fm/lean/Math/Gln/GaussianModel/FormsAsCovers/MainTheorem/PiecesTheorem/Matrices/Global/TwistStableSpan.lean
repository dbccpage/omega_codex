import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.InjectiveMatrix
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.RowRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.ActionOnSheaves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratingScalars

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.Room
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix MulOpposite
open Free (act)

local notation "I" => ℕ × ℕ × ℕ

variable {F Ω P ι κ α : Type} [OpField F] [OpField Ω] [Divisors P] {d k : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} [Fintype ι]
  [Fintype κ] {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} (R : T.Room) {o : Deg H} {u v w : ℝ × ℝ} {β : I → Y.Ring} {φ : F →ₒ Ω} {W : Plane S φ T.reserved}
  {𝒪 : Order Y.C F} {l l' : κ → ℕ} {b : ι → Deg H} {c c' : κ → Deg H} {f : κ → ι → I → Y.Ring} {s t : κ → I → Y.Ring}

def Splits (u : ℝ × ℝ) : Prop := 0 ≤ u ∧ ∃ x, Products.Lat.Divides Y ![1, x] (T.deg u) ↑((d + 1 : ℝ) ^ 2 • T.deg u) ∧ ∀ V : Set Site, V.Countable → ∀ η > (0 : ℝ), ∃ σ β z,
  R.Fresh 0 (T.deg (η, η)) σ ∧ R.Fresh 0 (T.deg (η, η)) β ∧ Lies Vᶜ (σ, β) ∧ (IsUnit (Y.seq β) ∧ Y.seq β ∈ Y.wideSec 0) ∧
  (∃ g : 𝔖, (∀ t ∈ T.reserved, g t = t) ∧ S.IsMirrored (g • z)) ∧ Lies (R.U ∪ V)ᶜ z ∧ Y.seq σ * up T.ι z = Y.seq β * Y.steady x

variable {R}

omit [Serves Y.C F] in
theorem Fresh.exists_div {a b : Deg H} {x δ} (h : R.Fresh a (b + T.deg u) β) (div : Products.Lat.Divides Y ![1, x] (T.deg u) (δ : Deg H)) (c : IsConvex δ.1) (k : IsConvex (b - a - δ).1) :
    ∃ s t, R.Fresh a b s ∧ R.Fresh a b t ∧ s + (fun _ => x.1) * t = β := by
  choose s m e using fun q => div.out k (β q) (Products.Lat.sec_of (h.sec q))
  obtain ⟨V, sub, count, on⟩ := h.lies.exists_countable
  obtain ⟨g, fix, off⟩ := Free.exists_into count (Nominal.lies fun j q => s q j) R.site
  have fresh (j) : R.Fresh a b (g • (s · j)) := have m (q) := Y.hasSwaps.copy g (Products.Lat.sec_of (V := (b - a).1) (m q j))
    ⟨m, (off.apply j).mono (Set.union_subset (Set.inter_subset_left.trans sub) R.off), Free.seq_mem m (sub_add_cancel (b - a) δ ▸ k.add c)⟩
  refine ⟨_, _, fresh 0, fresh 1, .trans (funext fun q => ?_) (on.fixed fix)⟩
  have same : g • x.1 = x.1 := smul_center g x
  simp [← e q, smul_mul', same]

theorem sec_copy {a b : Deg H} {l s t} {z : Up F} (A : T.Sited L 𝒪 a k) (B : T.Sited L 𝒪 b l) (c : IsConvex (b - a).1) (f : T.IsFree a b s) (h : T.IsFree a b t)
    (m : ∃ g : 𝔖, (∀ t ∈ T.reserved, g t = t) ∧ S.IsMirrored (g • z)) (off : Lies T.reservedᶜ z) (e : Y.seq s * up T.ι z = Y.seq t) : op z • sec A B s = sec A B t := by
  obtain ⟨g, fix, m⟩ := m
  have k := sec_mirrored (A := A) (B := B) c (f.smul fix) (h.smul fix) m ((off.image g).mono (Set.image_subset_iff.2 fun t n m => n (g.injective (fix _ m) ▸ m)))
    (by rw [seq_smul, seq_smul, map_smul, ← smul_mul', e])
  rw [sec_smul _ _ f fix, sec_smul _ _ h fix] at k
  exact Matrix.ext fun i j => MulAction.injective g ((smul_mul' ..).trans (congrFun₂ k i j))

variable (A : T.Sited L 𝒪 o k) (B : ∀ r, T.Sited L 𝒪 (c r) (l r)) (C : ∀ r, T.Sited L 𝒪 (c' r) (l' r)) (Z : Submodule (Up W.E)ᵐᵒᵖ ((Σ _ : Unit, Fin k) → Up W.E))

def column (s : κ → I → Y.Ring) : Matrix (Σ r, Fin (l r)) (Σ _ : Unit, Fin k) (Up F) := .of fun r c => sec A (B r.1) (s r.1) r.2 c.2

omit [Fintype κ] in
theorem column_eq (h : ∀ r, R.Fresh o (c r) (s r)) : column A B s = pushMat (fun _ => A.1) (B · |>.1) fun r _ => (h r).free.maps M :=
  Matrix.ext fun r _ => congrFun₂ (sec_eq A (B r.1) (h r.1).free) ..

theorem column_mul [DecidableEq κ] (h : ∀ r, R.Fresh o (c r) (s r)) (g : ∀ r, R.Fresh (c r) (c' r) β) :
    column A C (β * s ·) = blockDiagonal' (fun r => sec (B r) (C r) β) * column A B s := Matrix.ext fun ⟨r, i⟩ j => by
  rw [mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single r fun _ n => Finset.sum_eq_zero fun _ _ => by rw [blockDiagonal'_apply_ne _ _ _ n.symm, zero_mul]]
  simp only [blockDiagonal'_apply_eq]
  exact (congrFun₂ (sec_mul A (B r) (C r) (h r).free (g r).free ((g r).mul (h r)).free rfl) i j.2).symm

theorem fresh_one {a b : Deg H} (p : 0 ≤ u) (e : b - a = T.deg u) : R.Fresh a b 1 :=
  ⟨fun _ => e ▸ Y.all.one (T.nonneg p), .of_fixed smul_one, e ▸ Y.seq.map_one ▸ Y.wide.one (T.nonneg p)⟩

variable {E : Type} [OpField E] (ψ : Up F →+* E) (Z : Submodule Eᵐᵒᵖ ((Σ _ : Unit, Fin k) → E))

def hullOf (A : T.Frame L 𝒪 o k) (B : ∀ r, T.Frame L 𝒪 (c r) (l r)) (Z : Submodule Eᵐᵒᵖ ((Σ _ : Unit, Fin k) → E)) (fresh : ∀ r j, R.Fresh (b j) (c r) (f r j)) :=
  ⨆ p : {p : ι × _ // R.Fresh o (b p.1) p.2}, Z.map (Mx.lin ((Matrix.map · ψ) <| pushMat (fun _ => A) B fun r _ => ((fresh r _).mul p.2).free.maps M))

variable {A Z ψ} (Γ : Plane S φ T.reserved) (clears : T.Clears)
include Γ clears

theorem le_mul (E : Finset α) {s : α → κ → _} (fresh : ∀ t r, R.Fresh o (c r) (s t r)) (gen : ∀ r, T.Generates L (c r)) (p : 0 ≤ u) (g : R.Fresh 0 (T.deg u) β) (unit : IsUnit (Y.seq β) ∧ Y.seq β ∈ Y.wideSec 0)
    (e : ∀ r, c r + T.deg u = c' r) : mass (⨆ t : E, Z.map (Mx.lin ((Matrix.map · ψ) <| column A B (s t)))) ≤ mass (⨆ t : E, Z.map (Mx.lin ((Matrix.map · ψ) <| column A C (β * s t ·)))) := by
  classical
  have step (r) : R.Fresh (c r) (c' r) β := e r ▸ g.of
  choose w k using fun r => Γ.exists_left clears (gen r) (B r) (C r) p (step r) unit (e r)
  refine le_trans (le_of_eq ?_) (le_of_add_le_of_nonneg_left (mass_map (Mx.lin ((blockDiagonal' w).map ψ)) _).le ENNReal.toReal_nonneg)
  rw [Submodule.map_iSup]
  refine congrArg mass (iSup_congr fun t => ?_)
  rw [← Submodule.map_comp, ← Mx.lin_mul, ← Matrix.map_mul, column_mul A B C (fresh t) step, ← Matrix.mul_assoc, ← blockDiagonal'_mul]
  simp only [k, ← sec_one, ← column_mul A B B (fresh t) fun _ => fresh_one le_rfl (by simp), one_mul]

set_option maxHeartbeats 800000 in
theorem hull_le (fresh : ∀ r j, R.Fresh (b j) (c r) (f r j)) {δ : ℝ} (pos : 0 < δ) (splits : R.Splits (δ, 0) ∧ R.Splits (0, δ))
    (ample : ∀ j, IsConvex (b j - o - T.deg (((d + 1 : ℝ) ^ 2 + 2) • (δ, δ))).1) (convex : ∀ r, IsConvex (c r - o).1) (keeps : ∀ z : Up F, Lies R.Uᶜ z → ∀ x ∈ Z, ψ z • x ∈ Z)
    (rows : ∀ w ≥ 0, ∀ r, T.Generates L (c r + T.deg w) ∧ ∃ l, Nonempty (T.Sited L 𝒪 (c r + T.deg w) l)) (p : 0 ≤ w) (C : ∀ r, T.Sited L 𝒪 (c r + T.deg w) (l' r)) :
    mass (hullOf ψ A.1 (C · |>.1) Z fun r j => (fresh r j).add (T.deg w)) ≤ mass (hullOf ψ A.1 (B · |>.1) Z fresh) := by
  classical
  let J (v) := {p : ι × _ // R.Fresh o (b p.1 + T.deg v) p.2}
  let good (v) := ∀ w ≥ 0, v ≤ w → ∀ {l : κ → ℕ} (C : ∀ r, T.Sited L 𝒪 (c r + T.deg w) (l r)),
    mass (⨆ p : J v, Z.map (Mx.lin ((Matrix.map · ψ) <| column A C (f · p.1.1 * p.1.2)))) ≤ mass (hullOf ψ A.1 (B · |>.1) Z fresh)
  have up {v w} (l : v ≤ w) (r j) : R.Fresh (b j + T.deg v) (c r + T.deg w) (f r j) := (fresh r j).mono (sub_nonneg.2 l) (by rw [map_sub]; abel)
  have base {v} (l : v ≤ 0) : good v := fun w p _ _ C => by
    refine (mass_mono (iSup_le fun t => ?_)).trans (le_of_add_le_of_nonneg_left (mass_map (Mx.lin ((Matrix.map · ψ) <| blockDiagonal' fun r => sec (B r) (C r) 1)) _).le ENNReal.toReal_nonneg)
    have k : R.Fresh o (b t.1.1) t.1.2 := t.2.mono (neg_nonneg.2 l) (by rw [map_neg]; abel)
    have e := column_mul A B C (fun r => (fresh r _).mul k) fun _ => fresh_one p (add_sub_cancel_left ..)
    simp only [one_mul] at e
    beta_reduce; rw [e, Matrix.map_mul, Mx.lin_mul, Submodule.map_comp, column_eq A B fun r => (fresh r _).mul k]
    exact Submodule.map_mono (le_iSup_of_le ⟨t.1, k⟩ le_rfl)
  have step {u v η} (split : R.Splits u) (small : u ≤ (δ, δ)) (low : -(2 • (δ, δ)) ≤ v) (z : 0 < η) (k : good (v + (η, η))) : good (v + u) := fun w p l _ C => le_of_forall_lt fun _ lt => by
    obtain ⟨⟨u0, x, div, ratio⟩, E, lt⟩ := And.intro split (exists_finite _ lt)
    choose s t fs ft sum using fun p : J (v + u) => (p.2.of (c := o) (o := b p.1.1 + T.deg v + T.deg u)).exists_div div (Divisors.smul_mem (sq_nonneg _) (T.isConvex u0)) <| by
      convert! (ample p.1.1).add (T.isConvex (add_nonneg (neg_le_iff_add_nonneg.1 low) (smul_nonneg (sq_nonneg (d + 1 : ℝ)) (sub_nonneg.2 small)))) using 1
      refine (congrArg Subtype.val ?_).trans (Submodule.coe_add (p := Deg H) ..); simp only [map_add, map_smul, map_sub, map_nsmul]; module
    obtain ⟨V, count, on⟩ := exists_lies (f, fun p : E => t p)
    obtain ⟨σ, β, y, fσ, fβ, far, unit, mirrored, off, eq⟩ := ratio V count η z
    have η0 : (0 : ℝ × ℝ) ≤ (η, η) := ⟨z.le, z.le⟩
    have le := (le_add_of_nonneg_right u0).trans l
    choose _ n D using rows _ (add_nonneg p η0)
    refine lt.trans_le ((le_mul C (D · |>.some) Γ clears E (fun p r => (up l r _).mul p.2) (rows w p · |>.1) η0 fβ unit fun _ => by rw [map_add, add_assoc]).trans <|
      le_trans (mass_mono (iSup_le fun q => ?_)) (k _ (add_nonneg p η0) (add_le_add le le_rfl) (D · |>.some)))
    rw [lies_prod] at on far
    have seq {V s} (o : Lies V (s : I → Y.Ring)) : Lies V (Y.seq s) := o.of fun g e => by rw [← seq_smul, e]
    have comm {s : I → Y.Ring} {y : Y.flat.Fn} (a : Lies V s) (b : Lies Vᶜ y) := Apart.commute ⟨V, seq a, b⟩
    have away := (Yoneda.up T.ι).lies_iff.2 (off.mono (Set.compl_subset_compl.2 Set.subset_union_right))
    have a : R.Fresh o (b q.1.1.1 + T.deg (v + (η, η))) (β * s q) := (fβ.of).mul (fs q)
    have a' : R.Fresh o (b q.1.1.1 + T.deg (v + (η, η))) (σ * t q) := (fσ.of).mul (ft q)
    rintro _ ⟨z, m, rfl⟩
    refine Set.mem_of_eq_of_mem ?_ (Submodule.add_mem _ (Submodule.mem_iSup_of_mem ⟨(q.1.1.1, β * s q), a⟩ ⟨z, m, rfl⟩)
      (Submodule.mem_iSup_of_mem ⟨(q.1.1.1, σ * t q), a'⟩ ⟨_, keeps y (off.mono (Set.compl_subset_compl.2 Set.subset_union_left)) z m, rfl⟩))
    ext ⟨r, i⟩
    change ∑ j, _ * z j = ∑ j, _ * z j + ∑ j, _ * (ψ y * z j)
    refine .trans (Finset.sum_congr rfl fun j _ => ?_) Finset.sum_add_distrib
    have top := up (add_le_add le (le_refl (η, η))) r q.1.1.1
    have whole := (fβ.of (o := c r + T.deg (w + (η, η)))).mul ((up l r _).mul q.1.2)
    have rest : T.IsFree o (c r + T.deg (w + (η, η))) (β * (f r q.1.1.1 * q.1.1.2) - f r q.1.1.1 * (β * s q)) :=
      ⟨fun q => sub_mem (whole.sec q) ((top.mul a).sec q), (lies_prod.2 ⟨whole.free.2, (top.mul a).free.2⟩).of fun g e => (smul_sub ..).trans (congrArg (fun p => p.1 - p.2) e)⟩
    have e := sec_copy A (D r).some (by rw [add_sub_right_comm]; exact (convex r).add (T.isConvex (add_nonneg p η0))) (top.mul a').free rest mirrored
      (off.mono (Set.compl_subset_compl.2 (R.le.trans Set.subset_union_left))) <| by
        simp only [← sum q, RingHom.map_mul, RingHom.map_sub, RingHom.map_add, mul_assoc]
        rw [(comm (on.2.apply q) away).eq, ← mul_assoc (Y.seq σ), eq, (comm ((on.1.apply r).apply _) (seq far.2)).symm.left_comm, steady_apply]; noncomm_ring
    have add := sec_add A (D r).some (top.mul a).free rest
    rw [add_sub_cancel, ← e] at add
    refine (congrArg (ψ · * z j) (congrFun₂ add i j.2)).trans ?_
    rw [Matrix.add_apply, Matrix.smul_apply, op_smul_eq_mul, map_add ψ, map_mul ψ, add_mul, mul_assoc]; rfl
  have all (n : ℕ) : ∀ v : ℝ × ℝ, v.1 < n * δ → v.2 < n * δ → -(δ, δ) ≤ v → good v := by
    induction n with
    | zero => exact fun v a b _ => base ⟨by simpa using a.le, by simpa using b.le⟩
    | succ n k =>
      have n0 : 0 ≤ n * δ := by positivity
      have half (v : ℝ × ℝ) (a : v.1 < n * δ + δ) (b : v.2 < n * δ) (l : -δ ≤ v.1 ∧ -δ ≤ v.2) : good v := (lt_or_ge v.1 0).elim (fun z => k v (by linarith) b l) fun z => by
        obtain ⟨η, p, lt⟩ := exists_between (lt_min (sub_pos.2 a) (sub_pos.2 b))
        rw [lt_min_iff] at lt
        refine sub_add_cancel v _ ▸ step splits.1 ⟨le_rfl, pos.le⟩ ⟨?_, ?_⟩ p (k _ ?_ ?_ ⟨?_, ?_⟩) <;> simp <;> linarith
      intro v a b (l : -δ ≤ v.1 ∧ -δ ≤ v.2)
      rw [Nat.cast_succ, add_one_mul] at a b
      refine (lt_or_ge v.2 0).elim (fun z => half v a (by linarith) l) fun z => ?_
      obtain ⟨η, p, lt⟩ := exists_between (lt_min (sub_pos.2 a) (sub_pos.2 b))
      rw [lt_min_iff] at lt
      refine sub_add_cancel v _ ▸ step splits.2 ⟨pos.le, le_rfl⟩ ⟨?_, ?_⟩ p (half _ ?_ ?_ ⟨?_, ?_⟩) <;> simp <;> linarith
  obtain ⟨n, lt⟩ := exists_lt_nsmul pos (max w.1 w.2)
  rw [nsmul_eq_mul, max_lt_iff] at lt
  refine le_trans (le_of_eq (congrArg mass (iSup_congr fun t => ?_))) (all n w lt.1 lt.2 (le_trans (by simpa [Prod.le_def] using pos.le) p) w p le_rfl C)
  rw [column_eq A C fun r => (up le_rfl r _).mul t.2]

theorem hull_le' (fresh : ∀ r j, R.Fresh (b j) (c r) (f r j)) {δ : ℝ} (pos : 0 < δ) (splits : R.Splits (δ, 0) ∧ R.Splits (0, δ))
    (ample : ∀ j, IsConvex (b j - o - T.deg (((d + 1 : ℝ) ^ 2 + 2) • (δ, δ))).1) (convex : ∀ r, IsConvex (c r - o).1) (keeps : ∀ z : Up F, Lies R.Uᶜ z → ∀ x ∈ Z, ψ z • x ∈ Z)
    (rows : ∀ w ≥ 0, ∀ r, T.Generates L (c r + T.deg w) ∧ ∃ l, Nonempty (T.Sited L 𝒪 (c r + T.deg w) l)) (p : 0 ≤ w) {b'} (x : (b · + T.deg w) = b') (y : (c · + T.deg w) = c')
    (C : ∀ r, T.Sited L 𝒪 (c' r) (l' r)) (k : ∀ r j, R.Fresh (b' j) (c' r) (f r j)) : mass (hullOf ψ A.1 (C · |>.1) Z k) ≤ mass (hullOf ψ A.1 (B · |>.1) Z fresh) := by
  subst x y; exact hull_le B Γ clears fresh pos splits ample convex keeps rows p C

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.Room
