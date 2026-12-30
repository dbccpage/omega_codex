import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over RamanujanBound Matrix Yoneda NearSectionPair MulOpposite
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ

variable {F Ω P J ι κ ρ α β : Type} [OpField F] [OpField Ω] [OpField J] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} [Fintype ι]
  [Fintype κ] [Fintype ρ] [DecidableEq ρ] {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {B : Ground} {A : B.Tame tripleUltrafilter} {a o : Deg H} {U : Set Site} {ε : ℝ}

def Inner.spanRank (R : Inner Y H A) (U : Set Site) (x : Fin (R.n a) → Op A.L) (b : ι → Deg H) (c : κ → Deg H) (f : κ → ι → I → Y.Ring) : ℝ :=
  mass (⨆ p : {p : ι × _ // Joins a (b p.1) p.2 ∧ Lies Uᶜ p.2}, Mx.img (replicateCol Unit fun r : Σ r, Fin (R.n (c r)) => (R.act a (c r.1) (f r.1 p.1.1 * p.1.2) *ᵥ x) r.2))

namespace Yoneda

theorem exists_unmoved [MulAction 𝔖 α] [Nominal α] {J : Site ↪ Site} {x : α} (h : Lies (J '' U) x) : ∃ c, Lies U c ∧ QuaternionForms.move J c = x := by
  obtain ⟨V, l, c, o⟩ := h.exists_countable
  obtain ⟨g, e⟩ := Site.exists_extend (c.preimage J.injective) J.injective.injOn
  have k : Lies (J ⁻¹' V) (g⁻¹ • x) := (o.image g⁻¹).mono <| Set.image_subset_iff.2 fun t m => by
    obtain ⟨t, -, rfl⟩ := l m
    rw [Set.mem_preimage, ← e t m]; simpa
  exact ⟨_, k.mono fun _ m => J.injective.mem_set_image.1 (l m), (move_eq _ k e).trans (smul_inv_smul ..)⟩

theorem mass_columns (x : ι → κ → F) : mass (⨆ t, Mx.img (replicateCol Unit (x t))) = Mx.rk (of x)ᵀ := by
  rw [← mass_img]; congr 1; ext y
  rw [← iSup_univ, ← Finset.coe_univ]; refine (Submodule.mem_iSup_finset_iff_exists_sum ..).trans ⟨fun ⟨z, e⟩ => ?_, fun ⟨z, e⟩ => ⟨fun t => ⟨_, fun _ => z t, rfl⟩, .trans ?_ e⟩⟩
  · choose w k using (z · |>.2); exact ⟨(w · ()), .trans (by ext; simp [← k, mulVec, dotProduct]) e⟩
  ext; simp [mulVec, dotProduct]

theorem mass_span_le (φ : F →+* Ω) (ψ : J →+* Ω) {x : α → κ → F} {y : β → κ → J} (C : Matrix κ κ Ω) (h : ∀ t, ∃ s, C *ᵥ (ψ ∘ y s) = φ ∘ x t) :
    mass (⨆ t, Mx.img (replicateCol Unit (x t))) ≤ mass (⨆ s, Mx.img (replicateCol Unit (y s))) := le_of_forall_lt fun _ lt => by
  choose s e using h
  obtain ⟨E, lt⟩ := exists_finite _ lt
  refine lt.trans_le (le_trans ?_ (mass_mono (iSup_comp_le _ fun t : E => s t)))
  rw [mass_columns, mass_columns]
  have k : (of fun t : E => x t)ᵀ.map φ = C * (of fun t : E => y (s t))ᵀ.map ψ := Matrix.ext fun r t => (congrFun (e t) r).symm
  exact ((Mx.rk_map (fun a => norm_hom φ a) _).symm.trans (congrArg Mx.rk k)).trans_le ((Mx.rk_mul_le_right ..).trans_eq (Mx.rk_map (fun a => norm_hom ψ a) _))

theorem blocks_conj {k : ρ → ℕ} (x y : ∀ r, Matrix (Fin (k r)) (Fin (k r)) F) (m : ∀ r c, Matrix (Fin (k r)) (Fin (k c)) F) (r c) :
    (blockDiagonal' x * of (fun r c : Σ r, Fin (k r) => m r.1 c.1 r.2 c.2) * blockDiagonal' y) r c = (x r.1 * m r.1 c.1 * y c.1) r.2 c.2 := by
  obtain ⟨c, l⟩ := c
  rw [mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single c fun _ n => Finset.sum_eq_zero fun _ _ => by rw [blockDiagonal'_apply_ne _ _ _ n, mul_zero]]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ _ (blockDiagonal'_mulVec x (fun r => m r.1 c r.2 i) r.1 r.2) (blockDiagonal'_apply_eq ..)

theorem conj_pair [DecidableEq κ] {u v π : Matrix κ κ F} {p : Matrix Unit κ F} {q : Matrix κ Unit F} (inv : v * u = π) (idem : π * π = π) (pq : p * q = 1) (qp : q * p = u * π * v) :
    p * u * (v * q) = 1 ∧ v * q * (p * u) = π := by
  have e : u * (π * (v * q)) = q := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← qp, Matrix.mul_assoc, pq, Matrix.mul_one]
  refine ⟨?_, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc q, qp, mul_assoc, inv, ← mul_assoc, ← mul_assoc, inv, idem, idem]⟩
  rw [← e, ← Matrix.mul_assoc v, inv, ← Matrix.mul_assoc π, idem, Matrix.mul_assoc, e, pq]

theorem one_pushMat [Serves Y.C F] {a : ρ → Deg H} {k : ρ → ℕ} {𝒪} (Q : ∀ r, T.Frame L 𝒪 (a r) (k r)) (f) : blockDiagonal' (Q · |>.one) * pushMat Q Q f = pushMat Q Q f :=
  Matrix.ext fun r c => (blockDiagonal'_mulVec (Q · |>.one) (pushMat Q Q f · c) r.1 r.2).trans (congrFun₂ (one_mat (Q c.1) (Q r.1) (f r.1 c.1)) r.2 c.2)

section
variable [Serves Y.C F] {a : ρ → Deg H} {k : ρ → ℕ} {𝒪 : Order Y.C F} (Q : ∀ r, T.Sited L 𝒪 (a r) (k r))

def secMat (s : Matrix ρ ρ (I → Y.Ring)) : Matrix (Σ r, Fin (k r)) (Σ r, Fin (k r)) (Up F) := of fun r c => sec (Q c.1) (Q r.1) (QuaternionForms.move T.free (s r.1 c.1)) r.2 c.2

omit [Fintype ρ] [DecidableEq ρ] in
theorem secMat_eq {s : Matrix ρ ρ (I → Y.Ring)} (h : ∀ r c, T.IsFree (a c) (a r) (QuaternionForms.move T.free (s r c))) : secMat Q s = pushMat (Q · |>.1) (Q · |>.1) (h · · |>.maps M) :=
  Matrix.ext fun r c => congrFun₂ (sec_eq (Q c.1) (Q r.1) (h r.1 c.1)) r.2 c.2

omit [Fintype ρ] in
theorem secMat_one : secMat Q 1 = blockDiagonal' (Q · |>.one) := Matrix.ext fun ⟨r, i⟩ ⟨c, l⟩ => by
  rw [secMat, of_apply]; dsimp only
  obtain rfl | n := eq_or_ne r c
  · rw [one_apply_eq, Sites.move_one, sec_one, blockDiagonal'_apply_eq]
  have h : T.IsFree (a c) (a r) 0 := ⟨fun _ => zero_mem _, .of_fixed smul_zero⟩
  rw [one_apply_ne n, (exists_move_eq T.free _).choose_spec, smul_zero, blockDiagonal'_apply_ne _ _ _ n, add_eq_left.1 ((sec_add (Q c) (Q r) h h).symm.trans (congrArg _ (add_zero _)))]; rfl

end

namespace Sites
variable [Serves Y.C F] {N : Sites T A} {φ : F →ₒ Ω} (W : Plane S φ T.reserved) {k : Deg H → ℕ} (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (k a))

local notation "𝐞" => emb (Up (Over.C Y)) (Up F)

structure Germ (x : Fin (k a) → Op A.L) where
  row : Grand.Limit.IsConvex a.1
  Φ : Up W.E →+* UltraPower B.E tripleUltrafilter
  comp (z : Up F) : Φ (up W.j z) = N.Φ z
  z : Fin (k a) → Up W.E
  eq : ((R a row).V.map 𝐞).map N.Φ *ᵥ (A.ι ∘ x) = Φ ∘ z
  sites : Set Site
  countable : sites.Countable
  𝒵 : T.Family L fun _ : Unit => a + o
  stable : W.IsStable sites 𝒵
  same : W.Matches (fun _ => (R a row).1.1) 𝒵 (Mx.img (replicateCol Unit (z ·.2)))

variable {W R}

section
variable {deg : ρ → Deg H} (G : (inner R).Folding deg)

variable (N) in
def diag (x : ∀ r, Matrix (Fin (k (deg r))) (Fin (k (deg r))) (Up Y.C)) := (blockDiagonal' (x · |>.map 𝐞)).map N.Φ

theorem ι_block (row : ∀ r, Grand.Limit.IsConvex (deg r).1) (s : Prime.blocks Y deg) : Matrix.map (m := Σ r, Fin (k (deg r))) (n := Σ r, Fin (k (deg r))) ((inner R).block deg s) A.ι =
    N.diag (fun r => (R _ (row r)).U) * (secMat (fun r => (R _ (row r)).1) s).map N.Φ * N.diag fun r => (R _ (row r)).V := by
  rw [diag, diag, ← Matrix.map_mul, ← Matrix.map_mul]
  refine Matrix.ext fun r c => (congrFun₂ (ι_act R ⟨row _, row _, s.2 r.1 c.1⟩) r.2 c.2).trans ?_
  rw [map_apply, map_apply, secMat, blocks_conj (m := fun r c => sec (R _ (row c)).1 (R _ (row r)).1 (QuaternionForms.move T.free (s.1 r c))), Row.mat]

theorem diag_inv (row : ∀ r, Grand.Limit.IsConvex (deg r).1) : N.diag (fun r => (R _ (row r)).V) * N.diag (fun r => (R _ (row r)).U) = (secMat (fun r => (R _ (row r)).1) 1).map N.Φ := by
  rw [diag, diag, ← Matrix.map_mul, ← blockDiagonal'_mul, secMat_one]
  exact congrArg (Matrix.map · N.Φ) (congrArg blockDiagonal' (funext fun _ => Matrix.map_mul.symm.trans (congrArg (Matrix.map · 𝐞) (Row.inv _))))

variable {j : J →+* Up W.E} (h : W.Bounds j) {Φ : Up W.E →+* UltraPower B.E tripleUltrafilter} (comp : ∀ z, Φ (up W.j z) = N.Φ z) (i : J →+* Op A.L) (e : ∀ x, A.ι (i x) = Φ (j x))
  (const : ∀ c, N.κ c ∈ i.range)
include h comp e const

set_option maxHeartbeats 400000 in
theorem exists_unfold : ∃ p q : (Σ r, Fin (k (deg r))) → J, p ⬝ᵥ q = 1 ∧ vecMulVec (j ∘ q) (j ∘ p) = (blockDiagonal' fun r => W.lift (R _ (G.isConvex r)).one) ∧
    (∀ s u, i u = G.fold s → (j ∘ p) ⬝ᵥ W.lift (secMat (fun r => (R _ (G.isConvex r)).1) s) *ᵥ (j ∘ q) = j u) ∧
      (N.diag fun r => (R _ (G.isConvex r)).V) *ᵥ (A.ι <| G.V · ()) = (Φ <| j <| q ·) := by
  have block := ι_block (R := R) G.isConvex
  have inv := diag_inv (R := R) G.isConvex
  have mem (x r c) : N.diag (deg := deg) (k := k) x r c ∈ (Φ.comp j).range := by
    simp only [diag, map_apply, blockDiagonal'_apply]; split; exacts [(h.const _).imp fun _ k => (congrArg Φ k).trans (comp _), N.Φ.map_zero ▸ zero_mem _]
  obtain ⟨mu, mv⟩ := And.intro (mem fun r => (R _ (G.isConvex r)).U) (mem fun r => (R _ (G.isConvex r)).V)
  generalize (N.diag fun r => (R _ (G.isConvex r)).U) = u at block inv mu; generalize (N.diag fun r => (R _ (G.isConvex r)).V) = v at block inv mv
  have old {x} : x ∈ Set.range N.κ → A.ι x ∈ (Φ.comp j).range := fun ⟨c, k⟩ => (const c).imp fun y l => (e y).symm.trans (congrArg _ (l.trans k))
  have mul {α β γ : Type} [Fintype β] (x : Matrix α β _) (y : Matrix β γ _) := Matrix.map_mul (f := A.ι.toRingHom) (L := x) (M := y)
  obtain ⟨p, q, m, pq, qp, fold, val⟩ : ∃ (p : Matrix Unit (Σ r, Fin (k (deg r))) _) (q : Matrix (Σ r, Fin (k (deg r))) Unit _), (∀ r, p () r ∈ (Φ.comp j).range ∧ q r () ∈ (Φ.comp j).range) ∧
      p * q = 1 ∧ q * p = u * (secMat (fun r => (R _ (G.isConvex r)).1) 1).map N.Φ * v ∧
      (∀ s, A.ι (G.fold s) = (p * (u * (secMat (fun r => (R _ (G.isConvex r)).1) s).map N.Φ * v) * q) () ()) ∧ ∀ r, A.ι (G.V r ()) = q r () :=
    ⟨G.U.map A.ι, G.V.map A.ι, fun r => (G.const r).imp old old, (mul G.U G.V).symm.trans (by rw [G.UV]; simp), (mul G.V G.U).symm.trans ((congrArg (Matrix.map · A.ι) G.VU).trans (block 1)),
      fun s => by rw [← block]; exact congrFun₂ ((mul _ G.V).trans (congrArg (· * _) (mul G.U ((inner R).block deg s)))) () (), fun _ => rfl⟩
  obtain ⟨whole, back⟩ := conj_pair inv (by simp only [secMat_one, ← Matrix.map_mul, ← blockDiagonal'_mul, Letters.Basis.idem]) pq qp
  choose p' ep using fun c => show (p * u) () c ∈ (Φ.comp j).range from Subring.sum_mem _ (t := .univ) fun r _ => mul_mem (m r).1 (mu r c)
  choose q' eq using fun r => show (v * q) r () ∈ (Φ.comp j).range from Subring.sum_mem _ (t := .univ) fun c _ => mul_mem (mv r c) (m c).2
  have inj := (AddMonoidHomClass.isometry_of_norm _ (norm_hom Φ)).injective
  simp only [RingHom.comp_apply] at ep eq; rw [secMat_one] at back
  refine ⟨p', q', (AddMonoidHomClass.isometry_of_norm _ (norm_hom j)).injective (inj ?_), Matrix.ext fun r c => inj ?_, fun s t k => inj ?_, funext fun r => ?_⟩
  · simp only [dotProduct, map_sum, _root_.map_mul, ep, eq, _root_.map_one, ← mul_apply, whole, one_apply_eq]
  · rw [← blockDiagonal'_map _ _ (map_zero (up W.j)), map_apply, comp, ← map_apply (f := N.Φ) (M := blockDiagonal' _), ← back, mul_apply, Fintype.sum_unique, vecMulVec_apply, Φ.map_mul]; exact congrArg₂ _ (eq r) (ep c)
  · rw [← e, k, fold, mul_assoc, ← Matrix.mul_assoc p, Matrix.mul_assoc (p * u), Matrix.mul_assoc _ v]
    simp only [dotProduct, mulVec, map_sum, _root_.map_mul, Function.comp_apply, ep, eq, map_apply, comp]; rfl
  exact (congrArg (v *ᵥ · <| r) (funext val)).trans (eq r).symm

theorem exists_germ [IsChain Y deg] (clears : T.Clears) (fold : ∀ s, G.fold s ∈ i.range) (x : J) (pos : 0 < ε) : ∃ b z : Op A.L, IsUnit b ∧ ‖i x * b - z‖ ≤ ε ∧
    ∀ s, ∃ t, (∀ y, t ∣ y ↔ z ∣ y ∧ z ∣ G.fold s * y) ∧ ∀ r, ∃ g : Germ W R (a := deg r) fun l => G.V ⟨r, l⟩ () * t, g.Φ = Φ := by
  have fresh (s : Prime.blocks Y deg) (r c) : (T.room Set.countable_empty).Fresh (deg c + o) (deg r + o) (QuaternionForms.move T.free (s.1 r c)) :=
    ⟨(Joins.isFree ⟨G.isConvex c, G.isConvex r, s.2 r c⟩ T o).1, (lies_move _ (Nominal.lies _)).mono fun _ ⟨t, _, e⟩ => not_not.2 ⟨t, id, e⟩, spread_mem s r c⟩
  obtain ⟨p, q, pq, qp, val, back⟩ := exists_unfold G h comp i e const
  obtain ⟨b, z, V, unit, near, count, all⟩ := h.exists_matches (fun r => (R _ (G.isConvex r)).1.1) (fun r => (R _ (G.isConvex r)).generates) pq qp clears x pos
  have key {s u} (k : i u = G.fold s) := congrArg (op · • (j ∘ q)) (val s u k)
  replace key {s u} (k : i u = G.fold s) := (show W.lift (pushMat _ _ (fresh s · · |>.free.maps M)) *ᵥ (j ∘ q) = _ by
    rw [← vecMulVec_mulVec, qp, mulVec_mulVec, ← blockDiagonal'_map _ _ (map_zero (up W.j)), ← Matrix.map_mul, secMat_eq _ (fresh s · · |>.free), one_pushMat]).trans (key k)
  refine ⟨i b, i z, unit.map i, by rwa [← i.map_mul, ← i.map_sub, norm_hom], fun s => ?_⟩
  obtain ⟨u, val⟩ := fold s
  obtain ⟨t, trims⟩ := exists_trimmed z u
  obtain ⟨𝒵, stable, same⟩ := all _ u t (Plane.isLinear (fresh s)) (key val) (trims j)
  refine ⟨i t, val ▸ trims i, fun r => ⟨⟨G.isConvex r, Φ, comp, fun l => j (q ⟨r, l⟩ * t), funext fun l => ?_, V, count, _, stable.map (Plane.isLinear fun _ : Unit => fresh 1 r), ?_⟩, rfl⟩⟩
  · have k := congrFun back ⟨r, l⟩
    rw [diag, blockDiagonal'_map _ _ N.Φ.map_zero, blockDiagonal'_mulVec] at k
    simp only [Function.comp_apply, _root_.map_mul, ← k, mulVec, dotProduct, Finset.sum_mul, mul_assoc, e]; rfl
  convert same.map (fun _ : Unit => (R _ (G.isConvex r)).1.1) fun _ c => (fresh 1 r c).free.maps M using 1
  rw [← Mx.img_mul]; congr 1; ext l
  have k := congrArg (· ⟨r, l.2⟩ * j t) (key (i.map_one.trans G.fold.map_one.symm))
  simpa only [mulVec, dotProduct, Finset.sum_mul, mul_assoc, mul_apply, replicateCol_apply, _root_.map_mul, _root_.map_one, op_one, one_smul, pushMat, map_apply, of_apply, Function.comp_apply] using k.symm

end

set_option maxHeartbeats 800000 in
theorem mass_hull {E : Type} [OpField E] (ψ : Up F →+* E) {Φ : E →+* UltraPower B.E tripleUltrafilter} (comp : ∀ z, Φ (ψ z) = N.Φ z) (row : Grand.Limit.IsConvex a.1) {x : Fin (k a) → Op A.L} {z : Fin (k a) → E}
    (eq : ((R a row).V.map 𝐞).map N.Φ *ᵥ (A.ι ∘ x) = Φ ∘ z) (count : U.Countable) {b : ι → Deg H} {c : κ → Deg H} {f : κ → ι → I → Y.Ring} (above : ∀ j, T.Above a (b j))
    (high : ∀ r, Grand.Limit.IsConvex (c r - a).1) (fresh : ∀ r j, (T.room count).Fresh (b j + o) (c r + o) (QuaternionForms.move T.free (f r j))) :
    mass (Room.hullOf ψ (R a row).1.1 (fun r => (R (c r) (sub_add_cancel (c r) a ▸ (high r).add row)).1.1) (Mx.img (replicateCol Unit (z ·.2))) fresh) = (inner R).spanRank U x b c f := by
  classical
  have conv {b : Deg H} (k : Grand.Limit.IsConvex (b - a).1) : Grand.Limit.IsConvex b.1 := sub_add_cancel b a ▸ k.add row
  have down {b c s} (h : (T.room count).Fresh (b + o) (c + o) (QuaternionForms.move T.free s)) (q) : s q ∈ Y.all.sec ↑(c - b) := by
    obtain ⟨g, e⟩ := exists_move_eq T.free s; simpa [e] using Y.hasSwaps.copy g⁻¹ (h.sec q)
  let Q (r) := R _ (conv (high r))
  have map {m n} (x : Matrix (Fin m) (Fin n) (Up F)) (z) : x.map N.Φ *ᵥ Φ ∘ z = Φ ∘ ((Matrix.map · ψ) x *ᵥ z) := funext fun _ => by
    simp only [mulVec, dotProduct, Function.comp_apply, map_sum, _root_.map_mul, map_apply, comp]
  have val {j s} (h : (T.room count).Fresh (a + o) (b j + o) (QuaternionForms.move T.free s)) (r) : A.ι ∘ ((inner R).act a (c r) (f r j * s) *ᵥ x) =
      ((Q r).U.map 𝐞).map N.Φ *ᵥ Φ ∘ ((Matrix.map · ψ) (NearSectionPair.mat (R a row).1.1 (Q r).1.1 (((fresh r j).mul h).free.maps M)) *ᵥ z) := funext fun l => by
    refine (A.ι.toRingHom.map_mulVec ..).trans ((congrArg (· *ᵥ (A.ι ∘ x) <| l) (ι_act R (Joins.mul ⟨conv (above j).isConvex, conv (high r), down (fresh r j)⟩
      ⟨row, conv (above j).isConvex, down h⟩))).trans ?_)
    rw [Row.mat, ← map_move₂ T.free (· * ·) (fun g (s t : I → Y.Ring) => (smul_mul' g s t).symm), sec_eq _ _ ((fresh r j).mul h).free, Matrix.map_mul, Matrix.map_mul]
    exact congrFun (((mulVec_mulVec ..).symm.trans (congrArg _ eq)).trans ((mulVec_mulVec ..).symm.trans (congrArg _ (map ..)))) l
  have col (h : ∀ r, T.Maps M (a + o) (c r + o)) : (Matrix.map · ψ) (pushMat (fun _ : Unit => (R a row).1.1) (Q · |>.1.1) fun r _ => h r) * replicateCol Unit (fun r : Σ _ : Unit, Fin (k a) => z r.2) =
      replicateCol Unit fun r : Σ r, Fin (k (c r)) => ((Matrix.map · ψ) (NearSectionPair.mat (R a row).1.1 (Q r.1).1.1 (h r.1)) *ᵥ z) r.2 := Matrix.ext fun _ _ => by
    rw [mul_apply, Fintype.sum_sigma, Fintype.sum_unique]; rfl
  beta_reduce at col
  simp only [Q] at col
  simp only [Room.hullOf, ← Mx.img_mul, col]
  refine (mass_span_le Φ A.ι.toRingHom (blockDiagonal' fun r => ((Q r).V.map 𝐞).map N.Φ) fun ⟨(j, s), h⟩ => ?_).antisymm
    (mass_span_le A.ι.toRingHom Φ (blockDiagonal' fun r => ((Q r).U.map 𝐞).map N.Φ) fun ⟨(j, s), h, off⟩ => ?_)
  swap
  · obtain ⟨s, off, rfl⟩ := exists_unmoved (show Lies (T.free '' Uᶜ) s from h.lies.mono (compl_compl _).le)
    refine ⟨⟨(j, s), ⟨row, conv (above j).isConvex, down h⟩, off⟩, funext fun ⟨r, l⟩ => (blockDiagonal'_mulVec ..).trans ?_⟩
    refine (congrArg (((Q r).V.map 𝐞).map N.Φ *ᵥ · <| l) (val h r)).trans ?_
    rw [mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, Row.inv, map, mulVec_mulVec, ← Matrix.map_mul, one_mat]; rfl
  have k := T.fresh_move count (a := a + o) (b := b j + o) (by simpa using h.mem) (by simpa using (above j).isConvex) off
  exact ⟨⟨(j, _), k⟩, funext fun ⟨r, l⟩ => (blockDiagonal'_mulVec ..).trans (congrFun (val k r).symm l)⟩

namespace Germ
variable {x : Fin (k a) → Op A.L} (g : Germ W R x) (count : U.Countable)

def span : ∀ b, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj b) := T.generic ((T.room count).span g.𝒵)

omit [Serves Y.C F] in
theorem saturated (b) : Saturated (g.span count b) := saturated_closure _

omit [Serves Y.C F] in
theorem torsion_le : T.generic ⊥ ≤ g.span count := generic_mono bot_le

omit [Serves Y.C F] in
theorem preserves {b c s} (h : (T.room count).Fresh b c s) : Preserves (g.span count) (c - b) (Y.seq s) := (h.preserves _).generic

omit [Serves Y.C F] in
theorem preserves_scalar {b : Deg H} {x : Subring.center Y.Ring} (m : x.1 ∈ Y.all.sec b) : Preserves (g.span count) b (Y.steady x) := ((T.room count).preserves_scalar _ m).generic

theorem preserves_jets {u z} (h : W.Commutes g.sites u z) : Preserves (g.span count) (T.deg u) (up T.ι z) := (g.stable.keeps h).preserves.generic

set_option maxHeartbeats 800000 in
theorem grows (pencils : W.HasPencils) (clears : T.Clears) (ample : ∀ b : Deg H, Grand.Limit.IsConvex b.1 → T.Ample L (b + o)) : ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, ∀ (count : U.Countable)
    {ι κ : Type} [Fintype ι] [Fintype κ] {b : ι → Deg H} {c : κ → Deg H} {f : κ → ι → I → Y.Ring}, (∀ j, T.Above a (b j)) → (∀ r, Grand.Limit.IsConvex (c r - a).1) →
      ∀ fresh : ∀ r j, (T.room count).Fresh (b j + o) (c r + o) (QuaternionForms.move T.free (f r j)),
        Grows (fun v => mass ((Submodule.pi .univ fun j => g.span count (b j + o + T.deg v)).map (push L (fun r j => (fresh r j).free.maps M) v))) ((inner R).spanRank U x b c f) := by
  obtain ⟨V, few, on⟩ := exists_lies g.z
  refine ⟨_, few.preimage T.free.injective, fun U le count ι κ _ _ b c f above high fresh => ?_⟩
  classical
  have conv {b : Deg H} (k : Grand.Limit.IsConvex (b - a).1) : Grand.Limit.IsConvex b.1 := sub_add_cancel b a ▸ k.add g.row
  let Q (r) := R _ (conv (high r))
  exact (congrArg _ (mass_hull (up W.j).toRingHom g.comp g.row g.eq count above high fresh)).mp (pencils.grows clears count g.same g.stable (by
    rintro z off _ ⟨y, rfl⟩
    exact ⟨z • y, funext fun r => by
      simpa [mulVec, dotProduct] using ((on.apply r.2).apart off (Set.disjoint_image_right.2 (disjoint_compl_right.mono_left le))).commute.left_comm _⟩) (Q · |>.1) fresh
    (fun j => ⟨by simpa only [NearSectionPair.Above, add_sub_add_right_eq_sub] using above j, ample _ (conv (above j).isConvex)⟩) fun r => ⟨ample _ (conv (high r)), by simpa only [add_sub_add_right_eq_sub] using high r⟩)

end FormsAsCovers.Summit.Prime.Yoneda.Sites.Germ
