import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.Hull
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.SubmoduleBoxRanks

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Sites
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Model Model.Over Matrix NearSectionPair Hulls
open Grand.Limit (Divisors)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
variable {F K Ω' P α β κ : Type} [OpField F] [OpField K] [OpField Ω'] [Divisors P] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] {d : ℕ} {𝕏 : Model P d} {Y : 𝕏.Over}
  {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {B : Ground} {A : B.Tame tripleUltrafilter} {a b c o : Deg H} {U : Set Site}
  {N : Sites T A} {φ : F →ₒ Ω'} {W : Plane S φ T.reserved} {k : Deg H → ℕ} {R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (k a)} {J : Site ↪ Site}

local notation "Ω" => UltraPower (Ground.E B) tripleUltrafilter
local notation "𝐞" => emb (Up (Over.C Y)) (Up F)
local notation "𝓡" => Ground.SplitsAt.ring (Link.splits (Sites.toLink N))

variable (N) in
def localConst : Up Y.C →+* 𝓡 := (N.Φ.comp (𝐞).toRingHom).codRestrict _ fun c => N.splits.mem_ring.2 (N.isLocal (N.order.const c))

theorem farMat_eq {s} (j : Joins a b s) : (inner R).farMat a b s = ((R b j.2).U.map 𝐞).map N.Φ * (sec (R a j.1).1 (R b j.2).1 (QuaternionForms.move T.free s)).map N.Φ * ((R a j.1).V.map 𝐞).map N.Φ :=
  (ι_act R j).trans (by rw [Row.mat, Matrix.map_mul, Matrix.map_mul])

set_option maxHeartbeats 800000 in
theorem exists_column [DecidableEq κ] (w : κ) {Φ : Up W.E →+* Ω} (comp : ∀ z, Φ (up W.j z) = N.Φ z) (row : Cvx a.1) {Z : Matrix (Fin (k a)) κ (Up W.E)} {X : Matrix (Fin (k a)) κ (Op A.L)}
    (val : X.map A.ι = ((R a row).U.map 𝐞).map N.Φ * Z.map Φ) (one : W.lift (R a row).one * Z = Z) (few : U.Countable) {𝒵} (stable : W.IsStable U 𝒵)
    (same : W.Matches (fun _ : Unit => (R a row).1.1) 𝒵 (Mx.img (Z.submatrix (·.2) id))) : ∃ (e : κ → κ → 𝓡) (x : _) (g : Germ W R (a := a) x), FormsAsCovers.Hall.IsUnits e ∧ g.Φ = Φ ∧
      replicateCol Unit (A.ι ∘ x) = X.map A.ι * replicateCol Unit (e w · |>.1) ∧ ∀ i j, Lies B.rowsᶜ (e i j).1 ∧ ∀ r c, Commute (e i j).1 (A.ι (X r c)) := by
  obtain ⟨⟨V, count, on⟩, V', count', on'⟩ := And.intro (exists_lies fun r c => Z r c) (exists_lies fun r c => X r c)
  have : Nonempty κ := ⟨w⟩
  obtain ⟨c, V₀, units, -, apart, lies⟩ := FormsAsCovers.Hall.exists_units κ (Up Y.C) ((count.preimage T.free.injective).union (count'.preimage N.site.injective))
  let t (i j) := up W.j (𝐞 (QuaternionForms.move T.free (c i j)))
  have tu : FormsAsCovers.Hall.IsUnits t := ((units.map (moveHom T.free)).map (𝐞).toRingHom).map (up W.j).toRingHom
  have far (i j) : A.ι (N.κ (QuaternionForms.move N.site (c i j))) = (N.localConst (moveHom T.free (c i j))).1 := N.ι_κ _
  have off (i j) := N.κ.lies_iff.2 (lies_move N.site (lies i j))
  have comm (i j r l) : Commute (Z r l) (t i j) := (((on.apply r).apply l).apart ((up W.j).lies_iff.2 ((𝐞).lies_iff.2 (lies_move T.free (lies i j))))
    (Set.disjoint_image_right.2 (apart.mono_left Set.subset_union_left))).commute
  obtain ⟨s, fresh, const⟩ : ∃ s, (T.room Set.countable_empty).Fresh (a + o) (a + o) s ∧ Y.seq s = emb _ _ (QuaternionForms.move T.free (c w w)) := by
    obtain ⟨f, e⟩ := mk₃_surjective (c w w)
    choose f' e' using fun q => UltraPower.mk_surjective late (f q)
    refine ⟨_, T.fresh_move Set.countable_empty (s := (Y.const <| f' ·)) (fun _ => const_mem_sub ..) (by simpa using! Grand.Limit.IsConvex.zero) (by simpa using Nominal.lies _), ?_⟩
    rw [map_move (j := T.free) Y.seq fun g s => by rw [seq_apply, seq_apply, smul_mk₃]; exact congrArg _ (funext fun _ => fn_smul g _), map_move (j := T.free) (emb _ _) (map_smul _), ← e, seq_apply]
    exact congrArg _ (.trans (congrArg _ (funext fun q => by rw [fn_const, e'])) (emb_mk₃ _).symm)
  refine ⟨_, fun r => ∑ l, X r l * N.κ (QuaternionForms.move N.site (c w l)), ⟨row, Φ, comp, Z *ᵥ t w, ?_, U, few, _, stable.map (Plane.isLinear fun _ _ : Unit => fresh), ?_⟩,
    (units.map (moveHom T.free)).map N.localConst, rfl, Matrix.ext fun r _ => (map_sum A.ι ..).trans (Finset.sum_congr rfl fun l _ => (_root_.map_mul ..).trans (congrArg _ (far ..))), fun i j =>
      far i j ▸ ⟨A.ι.lies_iff.2 ((off i j).mono ((Set.image_subset_range ..).trans N.range_site.le)), fun r l =>
        (((on'.apply r).apply l).apart (off i j) (Set.disjoint_image_right.2 (apart.mono_left Set.subset_union_right))).commute.symm.map A.ι⟩⟩
  · rw [show (A.ι ∘ fun r => ∑ l, X r l * N.κ (QuaternionForms.move N.site (c w l))) = X.map A.ι *ᵥ (Φ ∘ t w) from funext fun r => (map_sum A.ι ..).trans
      (Finset.sum_congr rfl fun l _ => (_root_.map_mul ..).trans (congrArg _ ((far ..).trans (comp _).symm))), mulVec_mulVec, val, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, Row.inv,
      show ((R a row).P.map 𝐞).map N.Φ = (W.lift (R a row).one).map Φ from Matrix.ext fun _ _ => (comp _).symm, ← Matrix.map_mul, one]
    exact funext fun _ => (Φ.map_mulVec ..).symm
  convert same.map (fun _ : Unit => (R a row).1.1) fun _ _ => fresh.free.maps M using 1
  rw [← Mx.img_mul]
  refine .trans (b := Mx.img (of fun (r : Σ _ : Unit, Fin (k a)) l => Z r.2 l * t w w)) ?_ (congrArg _ (Matrix.ext fun r l => .symm ?_))
  · exact le_antisymm (Mx.img_le_img.2 ⟨replicateCol Unit (t w), Matrix.ext fun _ _ => by simp [mul_apply, mulVec, dotProduct, mul_assoc, tu.mul]⟩)
      (Mx.img_le_img.2 ⟨replicateRow Unit (t · w), Matrix.ext fun _ _ => by simp [mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc, tu.mul]⟩)
  rw [of_apply, (comm ..).eq, ← congrFun₂ one r.2 l, mul_apply, mul_apply, Fintype.sum_sigma, Fintype.sum_unique, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => .trans (congrArg (· * _) ((congrArg (up W.j) (congrFun₂ ((sec_eq (R a row).1 (R a row).1 fresh.free).symm.trans
    (sec_const _ fresh.free const)) r.2 i)).trans (_root_.map_mul ..))) (mul_assoc ..)

variable {x : Fin (k a) → Op A.L} (g : Germ W R x) (count : U.Countable) {u : α → Deg H} {v : β → Deg H} (p : ∀ i, Cvx (u i).1) (q : ∀ j, Cvx (v j).1)

def Germ.value (p : Cvx b.1) (s : I → Y.Ring) : Fin (k b) → Ω := (sec (R a g.row).1 (R b p).1 (QuaternionForms.move T.free s)).map N.Φ *ᵥ g.Φ ∘ g.z

set_option maxHeartbeats 800000 in
theorem Germ.vecMul_hull (above : ∀ i, Cvx (u i - a).1) {y : Matrix _ κ (Up W.E)}
    (spans : Mx.img y = Rk.closure (Room.hull (R a g.row).1.1 (fun i => (R _ (p i)).1.1) (Mx.img (replicateCol Unit fun r : Σ _ : Unit, Fin (k a) => g.z r.2)) ((T.room count).fresh_id _))) (D) :
    D ᵥ* y.map g.Φ = 0 ↔ ∀ i ⦃s⦄, Joins a (u i) s → Lies Uᶜ s → (D ⟨i, ·⟩) ⬝ᵥ g.value (p i) s = 0 := by
  simp only [Room.hull, ← Mx.img_mul] at spans
  have key {i s} (h : (T.room count).Fresh (a + o) (u i + o) (QuaternionForms.move T.free s)) : D ᵥ* (W.lift (pushMat (fun _ : Unit => (R a g.row).1.1) (fun i => (R _ (p i)).1.1)
      fun r _ => (((T.room count).fresh_id (u · + o) r i).mul h).free.maps M) * replicateCol Unit fun r : Σ _ : Unit, Fin (k a) => g.z r.2).map g.Φ = 0 ↔ (D ⟨i, ·⟩) ⬝ᵥ g.value (p i) s = 0 := by
    have val (r l) : (W.lift (pushMat (fun _ : Unit => (R a g.row).1.1) (fun i => (R _ (p i)).1.1) fun r _ => (((T.room count).fresh_id (u · + o) r i).mul h).free.maps M) *
        replicateCol Unit fun r : Σ _ : Unit, Fin (k a) => g.z r.2).map g.Φ ⟨r, l⟩ () = ((sec (R a g.row).1 (R _ (p r)).1 ((1 : Matrix α α (I → Y.Ring)) r i * QuaternionForms.move T.free s)).map N.Φ *ᵥ g.Φ ∘ g.z) l := by
      rw [sec_eq _ _ (((T.room count).fresh_id (u · + o) r i).mul h).free, map_apply, mul_apply, Fintype.sum_sigma, Fintype.sum_unique, map_sum]
      exact Finset.sum_congr rfl fun _ _ => (g.Φ.map_mul ..).trans (congrArg (· * _) (g.comp _))
    refine funext_iff.trans (Unique.forall_iff.trans (Eq.congr_left ((Fintype.sum_sigma _).trans ((Fintype.sum_eq_single i fun r n => Finset.sum_eq_zero fun l _ =>
      mul_eq_zero_of_right _ ((val r l).trans ?_)).trans (Finset.sum_congr rfl fun l _ => congrArg _ ((val i l).trans (by rw [one_apply_eq, _root_.one_mul]; rfl)))))))
    have h : T.IsFree (a + o) (u r + o) 0 := ⟨fun _ => zero_mem _, .of_fixed smul_zero⟩
    rw [one_apply_ne n, MulZeroClass.zero_mul, add_eq_left.1 ((sec_add (R a g.row).1 (R _ (p r)).1 h h).symm.trans (congrArg _ (add_zero _)))]; simp
  refine ((spans_iff.2 spans).map g.Φ D).trans ⟨fun h i s j l => ?_, fun h ⟨(i, s), new⟩ => ?_⟩
  · have fresh := T.fresh_move count (a := a + o) (b := u i + o) (by simpa using j.mem) (by simpa using above i) l
    exact (key fresh).1 (h ⟨(i, _), fresh⟩)
  obtain ⟨s, off, rfl⟩ := exists_unmoved (show Lies (T.free '' Uᶜ) s from new.lies.mono (compl_compl _).le)
  obtain ⟨γ, e⟩ := exists_move_eq T.free s
  exact (key new).2 (h i ⟨g.row, p i, fun q => by simpa [e] using Y.hasSwaps.copy γ⁻¹ (new.sec q)⟩ off)

theorem vecMul_diagonal' {k : α → ℕ} (E : ∀ i, Matrix (Fin (k i)) (Fin (k i)) K) (D i) : ((D ᵥ* blockDiagonal' E) ⟨i, ·⟩) = (D ⟨i, ·⟩) ᵥ* E i := funext fun _ =>
  (Fintype.sum_sigma _).trans ((Fintype.sum_eq_single i fun _ n => by simp [blockDiagonal'_apply_ne _ _ _ n]).trans (by simp [vecMul, dotProduct]))

theorem blocks_conj' {k : α → ℕ} {l : β → ℕ} (x : ∀ j, Matrix (Fin (l j)) (Fin (l j)) K) (y : ∀ i, Matrix (Fin (k i)) (Fin (k i)) K) (m : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) K) 
    (r : Σ j, Fin (l j)) (c : Σ i, Fin (k i)) :
    (blockDiagonal' x ⬝ of (fun (r : Σ j, Fin (l j)) (c : Σ i, Fin (k i)) => m r.1 c.1 r.2 c.2) ⬝ blockDiagonal' y) r c = (x r.1 ⬝ m r.1 c.1 ⬝ y c.1) r.2 c.2 :=
  (congrFun (vecMul_diagonal' y _ c.1) c.2).trans (Finset.sum_congr (s₁ := .univ) rfl fun i _ => congrArg (· * y c.1 i c.2) (blockDiagonal'_mulVec x (fun r => m r.1 c.1 r.2 i) r.1 r.2))

set_option maxHeartbeats 1600000 in
theorem Germ.exists_hull (above : ∀ i, Cvx (u i - a).1) (off : ∀ r, Lies (N.site '' Uᶜ)ᶜ (A.ι (x r))) {f : α → β → Y.Ring} (joins : ∀ i j, Joins (u i) (v j) fun _ => f i j) {y}
    (spans : Mx.img y = Rk.closure (Room.hull (R a g.row).1.1 (fun i => (R _ (p i)).1.1) (Mx.img (replicateCol Unit fun r : Σ _ : Unit, Fin (k a) => g.z r.2)) ((T.room count).fresh_id _)))
    {π : Matrix _ (Σ i, Fin (k (u i))) 𝓡} (idem : π * π = π) (val : π.map (𝓡).subtype = y.map g.Φ) {σ : Matrix (Σ j, Fin (k (v j))) (Σ i, Fin (k (u i))) 𝓡}
    (entry : ∀ r c, (σ r c).1 = N.Φ (sec (R _ (p c.1)).1 (R _ (q r.1)).1 (QuaternionForms.move T.free fun _ => moveHom J (f c.1 r.1)) r.2 c.2)) :
    ∃ E : Matrix (Σ i, Fin ((inner R).n (u i))) _ 𝓡, E * E = E ∧ (∀ D, D ᵥ* E.map (𝓡).subtype = 0 ↔ ∀ i, (inner R).KillsHull (a := a) (u i) (replicateCol Unit (A.ι ∘ x)) (D ⟨i, ·⟩)) ∧
      ∀ {K : Type} [OpField K] (ψ : 𝓡 →+* K), Mx.rk ((σ * π).map ψ) = Mx.rk (((inner R).joined J N.splits u v f ⬝ E).map ψ) := by
  let up {γ : Type} [DecidableEq γ] {u : γ → Deg H} (p : ∀ i, Cvx (u i).1) := blockDiagonal' fun i => (R _ (p i)).U.map N.localConst
  let down {γ : Type} [DecidableEq γ] {u : γ → Deg H} (p : ∀ i, Cvx (u i).1) := blockDiagonal' fun i => (R _ (p i)).V.map N.localConst
  have inv {γ : Type} [DecidableEq γ] [Fintype γ] {u : γ → Deg H} (p : ∀ i, Cvx (u i).1) : (down p * up p).map (𝓡).subtype = blockDiagonal' fun i => (R _ (p i)).one.map N.Φ := by
    simp only [up, down, ← blockDiagonal'_mul, ← Matrix.map_mul, Row.inv]; exact blockDiagonal'_map _ _ rfl
  have one {a b s} (j : Joins a b s) : (R b j.2).one.map N.Φ * (sec (R a j.1).1 (R b j.2).1 (QuaternionForms.move T.free s)).map N.Φ = (sec (R a j.1).1 (R b j.2).1 (QuaternionForms.move T.free s)).map N.Φ := by
    rw [← Matrix.map_mul, sec_eq _ _ (j.isFree T o), one_mat]
  have kills (D) := (congrArg (D ᵥ* ·) val).congr_left.trans (g.vecMul_hull count p above spans D)
  have inj {γ δ : Type} := Matrix.map_injective (m := γ) (n := δ) (𝓡).subtype_injective
  have first : down p * (up p * π) = π := by
    rw [← Matrix.mul_assoc]; refine inj (ext_iff_vecMul.2 fun D => ?_); beta_reduce
    rw [Matrix.map_mul, inv, ← vecMul_vecMul, ← sub_eq_zero, ← sub_vecMul]
    refine (kills _).2 fun i s j _ => (sub_dotProduct (fun l => (D ᵥ* blockDiagonal' fun i => (R _ (p i)).one.map N.Φ) ⟨i, l⟩) (D ⟨i, ·⟩) _).trans ?_
    rw [vecMul_diagonal' (k := (k <| u ·)) (fun i => (R _ (p i)).one.map N.Φ) D i, ← dotProduct_mulVec, Germ.value, mulVec_mulVec, one j, sub_self]
  have last : down q ⬝ up q ⬝ σ = σ := inj <| by
    beta_reduce; rw [Matrix.map_mul, inv]
    refine Matrix.ext fun r c => (blockDiagonal'_mulVec (fun j => (R _ (q j)).one.map N.Φ) (σ.map (𝓡).subtype · c) r.1 r.2).trans ?_
    simp only [map_apply, Subring.coe_subtype, entry]; exact congrFun₂ (one (Inner.joins_move (joins c.1 r.1) J)) r.2 c.2
  have conj : (inner R).joined J N.splits u v f = up q * σ * down p := inj <| Matrix.ext fun (r : Σ j, Fin (k (v j))) (c : Σ i, Fin (k (u i))) => by
    refine (congrFun₂ ((Inner.acts_val (joins c.1 r.1)).trans (farMat_eq (Inner.joins_move (joins c.1 r.1) J))) r.2 c.2).trans (.trans (blocks_conj' (fun j => ((R _ (q j)).U.map 𝐞).map N.Φ)
      (fun i => ((R _ (p i)).V.map 𝐞).map N.Φ) (fun j i => (sec (R _ (p i)).1 (R _ (q j)).1 (QuaternionForms.move T.free fun _ => moveHom J (f i j))).map N.Φ) r c).symm (congrFun₂ (g := (up q * σ * down p).map (𝓡).subtype) ?_ r c))
    exact .symm (Matrix.map_mul.trans (congrArg₂ _ (Matrix.map_mul.trans (congrArg₂ _ (blockDiagonal'_map _ _ rfl) (Matrix.ext entry))) (blockDiagonal'_map _ _ rfl)))
  have cancel : up p * π * down p * (up p * π) = up p * π := by rw [Matrix.mul_assoc, first, Matrix.mul_assoc, idem]
  refine ⟨up p * π * down p, (Matrix.mul_assoc ..).symm.trans (congrArg (· * down p) cancel), fun D => ?_, fun ψ => ?_⟩
  · refine .trans (b := (D ᵥ* (up p).map (𝓡).subtype) ᵥ* π.map (𝓡).subtype = 0) ?_ ((kills _).trans (forall_congr' fun i => .trans (forall₃_congr fun s j _ => ?_)
      (Inner.killsHull_iff (R := inner R) (Inner.cocountable count) fun r _ => off r).symm))
    · have step {x z : Matrix (Σ i, Fin (k (u i))) (Σ i, Fin (k (u i))) 𝓡} (h : D ᵥ* x.map (𝓡).subtype = 0) : D ᵥ* (x * z).map (𝓡).subtype = 0 :=
        (congrArg _ Matrix.map_mul).trans ((vecMul_vecMul ..).symm.trans ((congrArg (· ᵥ* _) h).trans (zero_vecMul _)))
      exact .trans ⟨fun h => cancel ▸ step h, step⟩ ((congrArg _ Matrix.map_mul).trans (vecMul_vecMul ..).symm).congr_left
    have unit (w : Unit → Ω) : w () = 0 ↔ w = 0 := ⟨fun e => funext fun _ => e, (congrFun · ())⟩
    refine .trans (Eq.congr_left ?_) (unit _)
    refine (congrArg (· ⬝ᵥ _) (.trans (by rw [blockDiagonal'_map _ _ rfl]; rfl) (vecMul_diagonal' (fun i => ((R _ (p i)).U.map 𝐞).map N.Φ) D i))).trans
      ((dotProduct_mulVec ..).symm.trans (congrArg (dotProduct _) (.trans ?_ (congrArg (· *ᵥ (A.ι ∘ x)) (farMat_eq (R := R) j).symm))))
    rw [Germ.value, ← g.eq, mulVec_mulVec, mulVec_mulVec]
  have e : up q * σ * down p * (up p * π * down p) = up q * (σ * π) * down p := by rw [← Matrix.mul_assoc _ _ (down p), Matrix.mul_assoc _ (down p), first, Matrix.mul_assoc (up q)]
  refine .trans ((Hulls.rk_le ψ (down q) (up p * π) ?_).antisymm (Hulls.rk_le ψ (up q) (down p) rfl)) (congrArg (Mx.rk <| Matrix.map · ψ)
    ((congrArg (fun y : Matrix (Σ j, Fin (k (v j))) (Σ i, Fin (k (u i))) 𝓡 => y ⬝ (up p * π * down p)) conj).trans e).symm)
  rw [← Matrix.mul_assoc (down q), Matrix.mul_assoc _ (down p), first, ← Matrix.mul_assoc, ← Matrix.mul_assoc, last, Matrix.mul_assoc, idem]

end FormsAsCovers.Summit.Prime.Yoneda.Sites
