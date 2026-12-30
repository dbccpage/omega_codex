import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.GenericRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SolutionSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.InnerMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.BlockTuple

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix NearSectionPair
open Grand.Limit (Divisors)
open Free (act act_act)

section
variable {K α β : Type} [OpField K] [Fintype α] [Fintype β] {m m' : α → Type} {n n' : β → Type} [∀ a, Fintype (m a)] [∀ a, Fintype (m' a)] [∀ b, Fintype (n b)] [∀ b, Fintype (n' b)]

def scaled (x : ∀ a b, Matrix (m a) (n b) K) (p : α → β → K) : Matrix (Σ a, m a) (Σ b, n b) K := .of fun r c => x r.1 c.1 r.2 c.2 * p r.1 c.1

theorem rk_scaled_le {x : ∀ a b, Matrix (m a) (n b) K} {y} {p : α → β → K} (U : ∀ a, Matrix (m' a) (m a) K) (V : ∀ b, Matrix (n b) (n' b) K) (e : ∀ a b, U a * x a b * V b = y a b)
    (c : ∀ a b i j, Commute (V b i j) (p a b)) : Mx.rk (scaled y p) ≤ Mx.rk (scaled x p) := by
  classical
  refine le_trans (le_of_eq (congrArg _ (Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ => ?_))) ((Mx.rk_mul_le_left _ (blockDiagonal' V)).trans (Mx.rk_mul_le_right (blockDiagonal' U) _))
  rw [mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single b fun _ n => by simp [blockDiagonal'_apply_ne _ _ _ n], scaled, of_apply, ← e, mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_apply, mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single a fun _ n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm], (c ..).right_comm]
  simp [scaled, Finset.sum_mul, mul_assoc]

theorem rk_scaled_map {K' E : Type} [OpField K'] [OpField E] (φ : K →ₒ E) (ψ : K' →+* E) (h : ∀ x, ‖ψ x‖ = ‖x‖) (x : ∀ a b, Matrix (m a) (n b) K) (y : ∀ a b, Matrix (m a) (n b) K')
    (p q) (e : ∀ a b, (x a b).map φ = (y a b).map ψ) (f : ∀ a b, φ (p a b) = ψ (q a b)) : Mx.rk (scaled x p) = Mx.rk (scaled y q) := by
  rw [← rk_hom φ, ← Mx.rk_map (φ := ψ) h]
  exact congrArg _ (Matrix.ext fun r c => (map_mul φ ..).trans ((congrArg₂ _ (congrFun₂ (e ..) r.2 c.2) (f ..)).trans (ψ.map_mul ..).symm))

theorem rk_unfold {ρ : Type} [Fintype ρ] {m : ρ → Type} [∀ i, Fintype (m i)] (x : α → β → Matrix (Σ i, m i) (Σ i, m i) K) (p : α → β → K) {U : Matrix Unit (Σ i, m i) K}
    {V : Matrix (Σ i, m i) Unit K} {T} (on : Lies T (U, V)) (off : ∀ a b, Lies Tᶜ (p a b)) (e : ∀ a b, V * U * x a b * (V * U) = x a b) :
    Mx.rk (.of fun a b => (U * x a b * V) () () * p a b) = Mx.rk (scaled (fun (a : α × ρ) (b : β × ρ) => .of fun r c => x a.1 b.1 ⟨a.2, r⟩ ⟨b.2, c⟩) fun a b => p a.1 b.1) := by
  have k := (rk_scaled_le (x := x) (p := p) (fun _ => U) (fun _ => V) (fun _ _ => rfl) fun a b i j => Apart.commute ⟨_, ((lies_prod.1 on).2.apply i).apply j, off a b⟩).antisymm
    (rk_scaled_le (fun _ => V) (fun _ => U) (fun a b => by simpa only [Matrix.mul_assoc] using e a b) fun a b i j => Apart.commute ⟨_, ((lies_prod.1 on).1.apply i).apply j, off a b⟩)
  exact le_antisymm ((Mx.rk_submatrix_le (scaled (U * x · · * V) p) (⟨·, ()⟩) (⟨·, ()⟩)).trans (k.trans_le
    (Mx.rk_submatrix_le (scaled (fun (a : α × ρ) (b : β × ρ) => .of fun r c => x a.1 b.1 ⟨a.2, r⟩ ⟨b.2, c⟩) fun a b => p a.1 b.1)
      (fun r : Σ _, Σ i, m i => ⟨(r.1, r.2.1), r.2.2⟩) fun r : Σ _, Σ i, m i => ⟨(r.1, r.2.1), r.2.2⟩)))
    ((Mx.rk_submatrix_le (scaled x p) (fun r : Σ a : α × ρ, m a.2 => ⟨r.1.1, r.1.2, r.2⟩) fun r : Σ a : β × ρ, m a.2 => ⟨r.1.1, r.1.2, r.2⟩).trans
      (k.ge.trans (Mx.rk_submatrix_le (.of fun a b => (U * x a b * V) () () * p a b) Sigma.fst Sigma.fst)))

variable (K α) in
def curry {ρ : Type} (M : ρ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module Kᵐᵒᵖ (M i)] : (∀ p : α × ρ, M p.2) ≃ₗ[Kᵐᵒᵖ] α → ∀ i, M i :=
  ⟨⟨⟨fun x b i => x (b, i), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun x p => x p.1 p.2, fun _ => rfl, fun _ => rfl⟩

theorem len_congr {M N M' N' : Type} [AddCommGroup M] [Module Kᵐᵒᵖ M] [AddCommGroup N] [Module Kᵐᵒᵖ N] [AddCommGroup M'] [Module Kᵐᵒᵖ M'] [AddCommGroup N'] [Module Kᵐᵒᵖ N']
    {f : M →ₗ[Kᵐᵒᵖ] N} {g : M' →ₗ[Kᵐᵒᵖ] N'} (a : M ≃ₗ[Kᵐᵒᵖ] M') (b : N ≃ₗ[Kᵐᵒᵖ] N') (e : ∀ x, g (a x) = b (f x)) : len f = len g := by
  rw [len, len, ← a.range_comp g, show g ∘ₗ a.toLinearMap = b.toLinearMap ∘ₗ f from LinearMap.ext e, LinearMap.range_comp, ← Submodule.map_bot b.toLinearMap, Rk.map_eq b.injective]

end

variable {F Ω P ρ α β : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {o : Deg H} {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {B : Ground} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ] [Fintype α] [Fintype β] {deg : ρ → Deg H} {φ : F →ₒ Ω}

local notation "𝐞" => emb (Up (Over.C Y)) (Up F)

namespace NearSectionPair
variable (T L o)

variable (deg) in
abbrev Twist (n : ℝ) := ∀ i, L.mod.obj (deg i + o + T.deg (n, n))

theorem isFree_block (s : Prime.blocks Y deg) (i j) : T.IsFree (deg j + o) (deg i + o) (QuaternionForms.move T.free (s.1 i j)) :=
  ⟨let ⟨g, e⟩ := exists_move_eq T.free (s.1 i j); fun q => by rw [add_sub_add_right_eq_sub, e]; exact Y.hasSwaps.copy g (s.2 i j q),
    (lies_move _ (Nominal.lies _)).mono (Set.image_univ.trans_le T.off_free.subset_compl_right)⟩

def sect (s : Prime.blocks Y deg) (n : ℝ) : T.Twist o L deg n →ₗ[Y.flat.Cᵐᵒᵖ] T.Twist o L deg n := .pi fun i => ∑ j, ((T.isFree_block o s i j).maps M).lim L (n, n) ∘ₗ .proj j

variable (deg) in
def raise (z : Y.flat.Fn) (m n : ℝ) : T.Twist o L deg m →ₗ[Y.flat.Cᵐᵒᵖ] T.Twist o L deg n := .piMap fun _ => act L _ _ z

theorem sect_apply (s : Prime.blocks Y deg) (n x i) : T.sect o L s n x i = ∑ j, ((T.isFree_block o s i j).maps M).lim L (n, n) (x j) := LinearMap.sum_apply ..

variable {T L o}

theorem lim_zero {a b s} (h : T.IsFree a b (QuaternionForms.move T.free s)) (z : s = 0) (v x) : (h.maps M).lim L v x = 0 := Subtype.ext <| by
  obtain ⟨g, e⟩ := exists_move_eq T.free s
  rw [Maps.val_ofSeq, e, z, smul_zero, map_zero, show L.limit.act _ _ (0 : Y.flat.Fn) = 0 by simpa using L.limit.add (a := a + T.deg v) (b := b + T.deg v) (zero_mem _) (zero_mem _)]
  exact zero_mulVec _

theorem sect_one (n x) : T.sect o L (1 : Prime.blocks Y deg) n x = x := funext fun i => by
  rw [sect_apply, Fintype.sum_eq_single i fun j n => lim_zero _ (one_apply_ne' n) ..]
  refine Subtype.ext ((Maps.val_ofSeq ..).trans ?_)
  obtain ⟨y, e⟩ := (x i).2
  obtain ⟨g, k⟩ := exists_move_eq T.free ((1 : Prime.blocks Y deg).1 i i)
  refine (congrArg (L.limit.act _ _ · *ᵥ (x i).1) ((congrArg Y.seq (k.trans ((congrArg _ (one_apply_eq i)).trans (smul_one g)))).trans Y.seq.map_one)).trans ?_
  rw [← e]
  exact (mulVec_mulVec ..).trans (congrArg (· *ᵥ y) ((L.limit.mul (Y.wide.one_mem_sub _) (Y.wide.one_mem_sub _)).trans (congrArg _ (one_mul _))))

theorem sect_raise {z : Y.Ring} {m n : ℝ} (l : m ≤ n) (k : z ∈ Y.all.sec (T.deg (n - m, n - m))) (on : Lies T.reserved z) (s : Prime.blocks Y deg) (x) :
    T.sect o L s n (T.raise o L deg (Y.steady z) m n x) = T.raise o L deg (Y.steady z) m n (T.sect o L s m x) := funext fun i =>
  (T.sect_apply ..).trans <| .trans (Finset.sum_congr rfl fun _ _ => Maps.lim_act L _ (u := (n - m, n - m)) (fun _ => k) (fun _ => on) ⟨sub_nonneg.2 l, sub_nonneg.2 l⟩ (by simp) _)
    ((congrArg (act L _ _ (Y.steady z)) (T.sect_apply o L s m x i)).trans (map_sum ..)).symm

variable (T L) in
def Doubles (a : ρ → Deg H) : Prop := ∀ n : ℕ, 0 < n → ∃ x : Fin 2 × Fin 2 → Subring.center Y.Ring, (∀ j, (x j).1 ∈ Y.all.sec (T.deg (n, n))) ∧
  ∀ i, ⨆ j, (act L (a i + T.deg (n, n)) (a i + T.deg (↑(2 * n), ↑(2 * n))) (Y.steady (x j))).range = ⊤

end NearSectionPair

namespace Sites
variable (N : Sites T A) (W : Standard S φ T.reserved) (D : ℕ)

variable (deg) in
structure Entry where
  s : Prime.blocks Y deg
  p : Op A.L
  (u z : Up F)
  lies : Lies B.rowsᶜ p
  eq : A.ι p = N.Φ u
  jets : W.Jets D (up φ u) z

def entry (s : Prime.blocks Y deg) : N.Entry deg W D := ⟨s, 1, 1, 1, .of_fixed smul_one, by simp, by
  rw [map_one]; exact ⟨W.one_mem D.cast_nonneg, .of_fixed smul_one, Pads.IsPoly.one.mono ⟨D.cast_nonneg, D.cast_nonneg⟩,
    fun l x => (W.act_one (sub_nonneg.2 l) (sub_le_self _ D.cast_nonneg) x).trans (one_smul ..).symm⟩⟩

instance : Zero (N.Entry deg W D) := ⟨N.entry W D 0⟩

variable {N W D}

variable (o L) in
def Entry.act (n : ℕ) (e : N.Entry deg W D) := T.sect o L e.s (n + D) ∘ₗ T.raise o L deg (up T.ι e.z) n (n + D)

theorem act_entry (s : Prime.blocks Y deg) (n) : (N.entry W D 1).act o L n ∘ₗ T.sect o L s n = (N.entry W D s).act o L n := LinearMap.ext fun x => by
  have k := sect_raise (T := T) (L := L) (o := o) (z := 1) (le_add_of_nonneg_right (a := (n : ℝ)) D.cast_nonneg) (Y.all.one (T.nonneg (by simp [Prod.le_def]))) (.of_fixed smul_one) s x
  rw [show Y.steady 1 = up T.ι (1 : Up F) from Y.steady.map_one.trans (map_one (up T.ι)).symm] at k; exact (sect_one ..).trans k.symm

variable [Serves Y.C F] {k : Deg H → ℕ} {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (k a)} (G : (inner R).Folding deg)

def Entry.val (e : N.Entry deg W D) : Op A.L := G.fold e.s * e.p

theorem rk_val (Z : α → β → N.Entry deg W D) : Mx.rk (.of (Z · · |>.val G)) = Mx.rk (NearSectionPair.matrix φ (fun (a : α × ρ) (b : β × ρ) (_ : Unit) => (T.isFree_block o (Z a.1 b.1).s a.2 b.2).maps M)
    (fun a b _ => up φ (Z a.1 b.1).u) (fun b => (R _ (G.isConvex b.2)).1) fun a => (R _ (G.isConvex a.2)).1) := by
  let Q (i) := R _ (G.isConvex i)
  have comm (a b) {c : Up Y.C} (h : Lies T.reserved c) : Commute (𝐞 c) (Z a b).u := Apart.commute ⟨_, (𝐞).lies_iff.2 h, (up φ).lies_iff.1 (Z a b).jets.lies⟩
  let x (a : α × ρ) (b : β × ρ) := (Q b.2).mat (Q a.2) ((Z a.1 b.1).s.1 a.2 b.2)
  let y (a : α × ρ) (b : β × ρ) := NearSectionPair.mat (Q b.2).1.1 (Q a.2).1.1 ((T.isFree_block o (Z a.1 b.1).s a.2 b.2).maps M)
  let u (a : α × ρ) (b : β × ρ) := (Z a.1 b.1).u
  have first := rk_unfold (fun a b => (inner R).block deg (Z a b).s) (Z · · |>.p) G.lies (Z · · |>.lies) fun a b => by
    rw [G.VU, ← Subring.coe_one (Prime.blocks Y deg), (inner R).block_mul G.isConvex, (inner R).block_mul G.isConvex, one_mul, _root_.mul_one]
  have second := rk_scaled_map A.ι N.Φ N.norm_Φ (fun (a : α × ρ) (b : β × ρ) => (inner R).act (deg b.2) (deg a.2) ((Z a.1 b.1).s.1 a.2 b.2)) x (fun a b => (Z a.1 b.1).p) u
    (fun a b => ι_act R ⟨G.isConvex _, G.isConvex _, (Z a.1 b.1).s.2 a.2 b.2⟩) fun a b => (Z a.1 b.1).eq
  have e (a b) : (Q a.2).U.map 𝐞 * y a b * (Q b.2).V.map 𝐞 = x a b := by simp only [x, y, Row.mat, sec_eq _ _ (T.isFree_block ..)]
  have third := (rk_scaled_le (p := u) _ _ e fun _ _ _ _ => comm _ _ (Row.lies ..).2.1).antisymm
    (rk_scaled_le (fun a : α × ρ => (Q a.2).V.map 𝐞) (fun b : β × ρ => (Q b.2).U.map 𝐞) (fun a b => by
      simp only [← e, ← Matrix.mul_assoc, ← Matrix.map_mul, Row.inv]
      rw [Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, one_mat, NearSectionPair.mat_one]) fun _ _ _ _ => comm _ _ (Row.lies ..).1)
  refine first.trans <| second.trans <| third.trans <| (rk_hom (up φ) _).symm.trans (congrArg _ (Matrix.ext fun _ _ => ?_))
  simp only [NearSectionPair.matrix, scaled, map_apply, of_apply, map_mul, Fintype.sum_unique (ι := Unit), y, u, Q]

include G in
theorem tendsto_size : Tendsto (fun n : ℕ => mass (⊤ : Submodule Y.flat.Cᵐᵒᵖ (T.Twist o L deg n)) / n ^ 2) atTop (𝓝 1) := by
  convert tendsto_finsetSum .univ fun i _ => (R _ (G.isConvex i)).generates.tendsto_dim (R _ (G.isConvex i)).1.1 using 2 with n
  · rw [mass, ← Submodule.pi_univ_bot, ← Submodule.pi_top .univ, Rk.pi, ENNReal.toReal_sum fun _ _ => Rk_finite _ _, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => congrArg (· / _) (tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds)
  simp only [← rk_one R]
  rw [← rk_blocks, show blockDiagonal' _ = G.V * G.U from G.VU ▸ Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => by
    obtain rfl | n := eq_or_ne i j
    exacts [by simp [Inner.block], by simp [Inner.block, n, blockDiagonal'_apply_ne, (inner R).act_zero (G.isConvex j) (G.isConvex i)]]]
  refine le_antisymm (le_trans ?_ ((Mx.rk_mul_le_left _ G.V).trans (Mx.rk_mul_le_right G.U _))) ((Mx.rk_mul_le_right ..).trans ((Mx.rk_le_rows _).trans (by simp)))
  rw [← Matrix.mul_assoc, G.UV, Matrix.one_mul, G.UV, Mx.rk_one]; simp

omit [Serves Y.C F] in
theorem len_act (Z : α → β → N.Entry deg W D) (n : ℕ) : len (system (a := fun b : β × ρ => deg b.2 + o) (b := fun a : α × ρ => deg a.2 + o) L
    (fun a b (_ : Unit) => (T.isFree_block o (Z a.1 b.1).s a.2 b.2).maps M) (fun a b _ => (Z a.1 b.1).z) n (n + D)) = len (blocks (Z · · |>.act o L n)) := by
  refine len_congr (curry Y.flat.C β fun i => L.mod.obj (deg i + o + T.deg (n, n))) (curry Y.flat.C α fun i => L.mod.obj (deg i + o + T.deg (n + D, n + D))) fun x => funext₂ fun a i => ?_
  simp only [curry, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [system_apply, blocks_apply, Finset.sum_apply, Fintype.sum_prod_type]; simp only [Fintype.sum_unique (ι := Unit), Entry.act, LinearMap.comp_apply, sect_apply]; rfl

variable (W D) in
abbrev mirror (c : T.Clears) : Mirror Y.flat.C (Entry.val (W := W) (D := D) G) where
  V n := T.Twist o L deg n
  W n := T.Twist o L deg (n + D)
  act := Entry.act o L
  zero := ⟨mul_eq_zero_of_left G.fold.map_zero _, fun _ => LinearMap.ext fun _ => funext fun _ => (T.sect_apply ..).trans (Finset.sum_eq_zero fun _ _ => lim_zero _ rfl ..)⟩
  size := tendsto_size G
  ranks {α β} _ _ Z := by
    rw [rk_val]
    simp only [← len_act]
    exact c.tendsto_system _ _ _ D.cast_nonneg (fun (a : α × ρ) (b : β × ρ) _ => (Z a.1 b.1).jets) fun b => (R _ (G.isConvex b.2)).generates

theorem tendsto_span (c : T.Clears) (h : T.Doubles L (deg · + o)) (Z : α → α → N.Entry deg W D) (a : α) {ι : Type} (s : ι → Prime.blocks Y deg) :
    Tendsto (fun n : ℕ => mass (⨆ g, (solve (Z · · |>.act o L n) a).map (T.sect o L (s g) n)) / n ^ 2) atTop
      (𝓝 (mass (⨆ g, (solve (left <| Entry.val G <| Z · ·) a).map (left (G.fold (s g)))))) := by
  have e (s) : (N.entry W D s).val G = G.fold s := _root_.mul_one _
  simp only [← e]
  refine (mirror W D G c).tendsto_span Z a ((e 1).trans G.fold.map_one) _ _ (fun _ _ => act_entry ..) fun n p => ?_
  obtain ⟨x, m, top⟩ := h n p
  have lies (j) : Lies T.reserved (x j).1 := .of_fixed fun g => let ⟨θ, _, _, _, a, b⟩ := Y.hasSwaps g (x j); by
    rw [← b, Subring.mem_center_iff.1 (x j).2 θ, mul_assoc, a, _root_.mul_one]
  have le {u : ℝ} : (n + u : ℝ) ≤ ↑(2 * n) + u := by simp [two_mul]
  have comm (j) (z : Y.flat.Fn) : Commute z (Y.steady (x j)) := by
    obtain ⟨z, rfl⟩ := mk₃_surjective z
    choose t e using fun q => show ∃ t, Y.fn t = z q from UltraPower.mk_surjective late (z q)
    rw [← funext e]; exact Commute.map (funext fun q => Subring.mem_center_iff.1 (x j).2 (t q)) Y.seq
  refine ⟨fun j => T.raise o L deg (Y.steady (x j)) _ _, fun j => T.raise o L deg (Y.steady (x j)) _ _, top_unique fun v _ => ?_,
    fun j v => ⟨fun e => .trans (congrArg (T.sect o L e.s _) (funext fun i => ?_)) (sect_raise le (by simpa [two_mul] using m j) (lies j) ..),
      fun g => sect_raise (by simp [two_mul]) (by simpa [two_mul] using m j) (lies j) ..⟩⟩
  · choose y e using fun i => (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) _ (v i)).1 (by simpa only [Finset.mem_univ, iSup_true] using (top i).ge trivial)
    choose t k using fun i j => (y i j).2
    rw [← funext e, ← Finset.sum_fn]; exact Submodule.sum_mem_iSup fun j => ⟨(t · j), funext (k · j)⟩
  have z {v w} (l) := wideSec_mono (T.step (a := deg i + o) (v := v) (w := w) l) (T.poly_mem (v := (D, D)) ⟨D.cast_nonneg, D.cast_nonneg⟩ e.jets.poly)
  have y {v w} (l) := wideSec_mono (T.step (a := deg i + o) (v := v) (w := w) l) (steady_mem (m j))
  exact (act_act L (y (by simp [two_mul])) (z (by simp)) _).trans ((congrArg (act L _ _ · _) (comm j _)).trans (act_act L (z (by simp)) (y (by simp [two_mul, add_right_comm])) _).symm)

end FormsAsCovers.Summit.Prime.Yoneda.Sites
