import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Defs

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix Finset

local notation "I" => ℕ × ℕ × ℕ

variable {B : Ground} {P ρ ν σ : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg H}

theorem rk_blockDiagonal' {K : Type} [OpField K] {n : ρ → ℕ} (p : ∀ q, Matrix (Fin (n q)) (Fin (n q)) K) : Mx.rk (blockDiagonal' p) = ∑ q, Mx.rk (p q) := by
  have e v q a : (blockDiagonal' p *ᵥ v) ⟨q, a⟩ = (p q *ᵥ (v ⟨q, ·⟩)) a := by
    rw [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single q fun r h => by simp [blockDiagonal'_apply_ne _ _ _ h.symm]]; simp [mulVec, dotProduct]
  have : Mx.img (blockDiagonal' p) = (Submodule.pi .univ fun q => Mx.img (p q)).comap (LinearEquiv.piCurry Kᵐᵒᵖ fun q (_ : Fin (n q)) => K).toLinearMap := by
    refine Submodule.ext fun v => ⟨by rintro ⟨w, rfl⟩ q -; exact ⟨_, funext fun a => (e w q a).symm⟩, fun m => ?_⟩
    choose w h using fun q => m q trivial
    exact ⟨fun x => w x.1 x.2, funext fun x => (e ..).trans (congrFun (h x.1) x.2)⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (Mx.rk_nonneg _) (sum_nonneg fun _ _ => Mx.rk_nonneg _), ENNReal.ofReal_sum_of_nonneg fun _ _ => Mx.rk_nonneg _]
  simp only [← Mx.Rk_img]
  rw [← Rk.pi, this, ← Rk.comap_eq (f := (LinearEquiv.piCurry Kᵐᵒᵖ fun q (_ : Fin (n q)) => K).toLinearMap) (LinearEquiv.surjective _)]; simp

theorem exists_within {α : Type} [MulAction 𝔖 α] [Nominal α] (x : α) {S T : Set Site} (c : S.Countable) (l : S ⊆ T) (room : (T \ S).Infinite) :
    ∃ g : 𝔖, (∀ s ∈ S, g s = s) ∧ Lies T (g • x) := by
  classical
  obtain ⟨U, -, k, o⟩ := (Nominal.lies x).exists_countable
  obtain ⟨f, inj⟩ := Set.countable_iff_exists_injOn.1 (c.union k)
  have m n := (room.natEmbedding _ n).2
  obtain ⟨g, e⟩ := Site.exists_extend (c.union k) (f := fun t => if t ∈ S then t else room.natEmbedding _ (f t)) fun s a t b e => by
    dsimp only at e; split_ifs at e with p q q
    exacts [e, ((m _).2 (e ▸ p)).elim, ((m _).2 (e ▸ q)).elim, inj a b ((room.natEmbedding _).injective (Subtype.ext e))]
  refine ⟨g, fun s n => by simpa [n] using e s (.inl n), (o.image g).mono (Set.image_subset_iff.2 fun s n => ?_)⟩
  rw [Set.mem_preimage, e s (.inr n)]; split; exacts [l ‹_›, (m _).1]

variable (Y deg) in
def blocks : Subring (Matrix ρ ρ (I → Y.Ring)) where
  carrier := {s | ∀ i j q, s i j q ∈ Y.all.sec ↑(deg i - deg j)}
  zero_mem' _ _ _ := zero_mem _
  add_mem' a b i j q := add_mem (a i j q) (b i j q)
  neg_mem' a i j q := neg_mem (a i j q)
  one_mem' i j q := by rw [one_apply]; split; exacts [‹i = j› ▸ Y.all.one_mem_sub _, zero_mem _]
  mul_mem' a b i k q := by rw [mul_apply, Finset.sum_apply]; exact sum_mem fun j _ => Y.all.mul_mem_sub (b j k q) (a i j q)

def blocks.single (i j : ρ) (s : I → Y.Ring) (m : ∀ q, s q ∈ Y.all.sec ↑(deg i - deg j)) : blocks Y deg :=
  ⟨.single i j s, fun a b q => by rw [single_apply]; split_ifs with e; exacts [e.1 ▸ e.2 ▸ m q, zero_mem _]⟩

def blocks.copy (g : 𝔖) (s : blocks Y deg) : blocks Y deg := ⟨g • s.1, fun i j q => Y.hasSwaps.copy g (s.2 i j q)⟩

namespace Inner
variable (R : Inner Y H A) (deg)

def block (s : Matrix ρ ρ (I → Y.Ring)) : Matrix (Σ i, Fin (R.n (deg i))) (Σ i, Fin (R.n (deg i))) (Op A.L) := .of fun p q => R.act _ _ (s p.1 q.1) p.2 q.2

structure Folding where
  isConvex (i) : Grand.Limit.IsConvex (deg i).1
  U : Matrix Unit (Σ i, Fin (R.n (deg i))) (Op A.L)
  V : Matrix (Σ i, Fin (R.n (deg i))) Unit (Op A.L)
  UV : U * V = 1
  VU : V * U = R.block deg 1
  lies : Lies B.rows (U, V)
  const (p) : U () p ∈ Set.range R.κ ∧ V p () ∈ Set.range R.κ

variable {deg}

theorem block_mul (c : ∀ i, Grand.Limit.IsConvex (deg i).1) (s t : blocks Y deg) : R.block deg s * R.block deg t = R.block deg ↑(s * t) := by
  have J (s : blocks Y deg) i j : Joins (deg j) (deg i) (s.1 i j) := ⟨c j, c i, s.2 i j⟩
  ext p q : 1
  simp only [block, of_apply, Subring.coe_mul, mul_apply, R.act_sum (c _) (c _) fun j => (J s p.1 j).mul (J t j q.1), ← R.mul (J t _ _) (J s _ _), Matrix.sum_apply, Fintype.sum_sigma]

theorem nonempty_folding (c : ∀ i, Grand.Limit.IsConvex (deg i).1) (one : ∑ i, Mx.rk (R.act (deg i) (deg i) 1) = 1) : Nonempty (R.Folding deg) := by
  have e : R.block deg 1 = blockDiagonal' fun i => R.act (deg i) (deg i) 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩ : 1
    obtain rfl | n := eq_or_ne i j
    exacts [by simp [block], by simp [block, n, blockDiagonal'_apply_ne, R.act_zero (c _) (c _)]]
  have each : ∀ p q, ∃ x, Lies R.own x ∧ R.κ x = R.block deg 1 p q := fun ⟨i, a⟩ ⟨j, b⟩ => by
    obtain rfl | n := eq_or_ne i j
    exacts [by simpa [e] using R.one a b (c i), ⟨0, (lying _ _).zero_mem, by simp [e, blockDiagonal'_apply_ne, n]⟩]
  choose p l k using each
  replace k : (Matrix.of p).map R.κ.toRingHom = R.block deg 1 := Matrix.ext k
  replace l : Lies R.own p := lies_pi.2 fun _ => lies_pi.2 (l _)
  have rank : Mx.rk (R.block deg 1) = 1 := by rw [e, rk_blockDiagonal', one]
  obtain ⟨V, U, a, b, -⟩ := Mx.exists_equivalent (p := .of p) (q := (1 : Matrix Unit Unit _))
    (Matrix.map_injective (f := R.κ.toRingHom) R.κ.injective (by simpa only [Matrix.map_mul, k, mul_one] using! R.block_mul c 1 1)) (mul_one 1)
    (by rw [← Mx.rk_map (φ := R.κ.toRingHom) (norm_hom R.κ.toRingHom), k, rank]; simp)
  obtain ⟨g, f, o⟩ := exists_within (Matrix.of.symm U, Matrix.of.symm V) (B.countable.mono (R.room.1.trans Set.subset_union_left)) R.room.1 R.room.2
  let φ := R.κ.toRingHom.comp (MulSemiringAction.toRingHom 𝔖 _ g)
  rw [Prod.smul_mk, lies_prod] at o
  exact ⟨c, U.map φ, V.map φ, by rw [← Matrix.map_mul, b]; simp, by rw [← Matrix.map_mul, a, ← k]; exact congrArg ((Matrix.of ·|>.map R.κ)) (l.fixed f),
    lies_prod.2 (o.imp (fun o => lies_pi.2 fun i => lies_pi.2 fun j => R.κ.lies_iff.2 ((o.apply i).apply j)) fun o => lies_pi.2 fun i => lies_pi.2 fun j => R.κ.lies_iff.2 ((o.apply i).apply j)),
    fun _ => ⟨⟨_, rfl⟩, _, rfl⟩⟩

theorem isLocal_κ (h : B.SplitsAt tripleUltrafilter) {x} : x ∈ Set.range R.κ → B.IsLocal (A.ι x)
  | ⟨c, k⟩ => let ⟨u, e, m⟩ := R.κ_mem c; k ▸ e ▸ h.isLocal ⟨u, B.mem_seqs.2 fun q => B.le (m q)⟩

def ring (h : B.SplitsAt tripleUltrafilter) : Subring (Op A.L) :=
  (h.ring ⊓ (⨅ (q) (g : R.group), ((B.act g).toRingHom.eqLocus (.id _)).comap (Pi.evalRingHom _ q)).map (UltraPower.mk tripleUltrafilter)).comap A.ι.toRingHom

theorem mem_ring {h x} : x ∈ R.ring h ↔ B.IsLocal (A.ι x) ∧ ∃ u, A.ι x = UltraPower.mk tripleUltrafilter u ∧ ∀ q, ∀ g ∈ R.group, B.act g (u q) = u q :=
  and_congr .rfl (exists_congr fun u => and_comm.trans (and_congr eq_comm (Subring.mem_iInf.trans (forall_congr' fun _ => Subring.mem_iInf.trans Subtype.forall))))

namespace Folding
variable {R} (F : R.Folding deg) (h : B.SplitsAt tripleUltrafilter)

def fold : blocks Y deg →+* Op A.L :=
  .mk' ⟨⟨fun s => (F.U * R.block deg s * F.V) () (), by rw [Subring.coe_one, ← F.VU, ← Matrix.mul_assoc, F.UV, Matrix.one_mul, F.UV]; rfl⟩, fun s t => by
    have : F.U * R.block deg ↑(s * t) * F.V = F.U * R.block deg s * F.V * (F.U * R.block deg t * F.V) := by
      nth_rw 1 [← mul_one s]; rw [← R.block_mul F.isConvex, ← R.block_mul F.isConvex, Subring.coe_one, ← F.VU]; simp only [Matrix.mul_assoc]
    exact (congrFun₂ this () ()).trans (mul_apply.trans (Fintype.sum_unique _))⟩ fun s t => by
    have : R.block deg ↑(s + t) = R.block deg s + R.block deg t :=
      Matrix.ext fun p q => congrFun₂ (R.add ⟨F.isConvex _, F.isConvex _, s.2 p.1 q.1⟩ ⟨F.isConvex _, F.isConvex _, t.2 _ _⟩) ..
    exact congrFun₂ (show F.U * R.block deg ↑(s + t) * F.V = F.U * R.block deg s * F.V + F.U * R.block deg t * F.V by rw [this, Matrix.mul_add, Matrix.add_mul]) () ()

theorem fold_apply (s) : F.fold s = (F.U * R.block deg s * F.V) () () := rfl

theorem fold_mem (s) : F.fold s ∈ R.ring h :=
  have k {x} (m : x ∈ Set.range R.κ) : x ∈ R.ring h :=
    R.mem_ring.2 ⟨R.isLocal_κ h m, let ⟨c, k⟩ := m; k ▸ (R.κ_mem c).imp fun _ => .imp_right fun m q g _ => B.act_const g (m q)⟩
  sum_mem fun q _ => mul_mem (sum_mem fun p _ => mul_mem (k (F.const p).1) <|
    have J : Joins _ _ _ := ⟨F.isConvex _, F.isConvex _, s.2 p.1 q.1⟩; R.mem_ring.2 ⟨R.isLocal J _ _, R.fixed J ..⟩) (k (F.const q).2)

theorem fold_copy {g g' : 𝔖} (f : ∀ t ∈ B.rows, g' t = t) (k : ∀ t, g' (R.site t) = R.site (g t)) (s) : F.fold (blocks.copy g s) = g' • F.fold s := by
  have e : R.block deg (blocks.copy g s) = g' • R.block deg s := Matrix.ext fun p q => congrFun₂ (R.smul ⟨F.isConvex _, F.isConvex _, s.2 p.1 q.1⟩ f k) ..
  obtain ⟨(u : g' • F.U = F.U), (v : g' • F.V = F.V)⟩ := Prod.ext_iff.1 (F.lies.fixed f)
  rw [fold_apply, e, ← u, ← v]; simp only [fold_apply, mul_apply, smul_sum, smul_mul', Matrix.smul_apply]

theorem lies_fold {S : Set Site} {s : blocks Y deg} (l : Lies S s.1) : Lies (B.rows ∪ R.site '' S) (F.fold s) := by
  obtain ⟨T, sub, k, l⟩ := l.exists_countable
  refine ⟨B.rows ∪ R.site '' T, by gcongr, (B.countable.mono Set.subset_union_left).union (k.image _), fun g' f => ?_⟩
  obtain ⟨g, e⟩ := R.exists_perm fun t m => f t (.inl m)
  rw [← F.fold_copy (fun t m => f t (.inl m)) e]
  exact congrArg _ (Subtype.ext (l.fixed fun t m => R.site.injective ((e t).symm.trans (f _ (.inr ⟨t, m, rfl⟩)))))

def tuple (D : blocks Y deg) (sq : D * D = 0) (scalar : Lies ∅ D.1) : Tuple A where
  ops := .range F.fold
  isLocal := fun ⟨s, e⟩ => e ▸ (F.fold_mem h s).1
  copy f := fun ⟨s, e⟩ => let ⟨_, k⟩ := R.exists_perm f; ⟨_, e ▸ F.fold_copy f k s⟩
  group := R.group
  fixed := fun ⟨s, e⟩ => e ▸ (R.mem_ring.1 (F.fold_mem h s)).2
  d := F.fold D
  d_mem := ⟨D, rfl⟩
  d_lies := (F.lies_fold scalar).mono (by simp)
  d_sq := by rw [← _root_.map_mul, sq, _root_.map_zero]

def on (c : B.Cell tripleUltrafilter) (m : ℕ) : blocks Y deg →+* Op (c.Λ m).L := (h.loc c m).comp ((A.ι.toRingHom.comp F.fold).codRestrict _ fun s => (F.fold_mem h s).1)

theorem on_apply (c m s) : F.on h c m s = c.loc m (A.ι (F.fold s)) := rfl

end Folding

end Inner

section
variable [Fintype ν] [DecidableEq ν] [Fintype σ] [LinearOrder σ] {C : Type} [CommRing C]

def koszulBlocks (x : ν → σ → C) : Matrix (Finset σ × ν) (Finset σ × ν) C := blockDiagonal fun k => LinearMap.toMatrix' (RamanujanBound.Koszul.d (x k))

theorem koszulBlocks_sq (x : ν → σ → C) : koszulBlocks x * koszulBlocks x = 0 := by
  simp only [koszulBlocks, ← blockDiagonal_mul, ← LinearMap.toMatrix'_comp, show ∀ k, RamanujanBound.Koszul.d (x k) ∘ₗ RamanujanBound.Koszul.d (M := C) (x k) = 0 from
    fun k => LinearMap.ext (RamanujanBound.Koszul.d_d _), _root_.map_zero, ← Pi.zero_def, blockDiagonal_zero]

omit [Fintype ν] in
theorem koszulBlocks_mem (x : ν → σ → C) (p q) {G : AddSubgroup C} (h : p.2 = q.2 → #p.1 = #q.1 + 1 → ∀ i, x p.2 i ∈ G) : koszulBlocks x p q ∈ G := by
  rw [koszulBlocks, blockDiagonal_apply]
  split_ifs with e
  swap; exact zero_mem _
  rw [LinearMap.toMatrix'_apply, RamanujanBound.Koszul.d_apply]
  refine sum_mem fun i n => zsmul_mem ?_ _
  by_cases k : p.1.erase i = q.1
  exacts [by simpa [k] using h e (k ▸ (card_erase_add_one n).symm) i, by simp [k]]

variable (g h : ν → Deg H) (x : ν → σ → Subring.center Y.Ring) (m : ∀ k i, (x k i).1 ∈ Y.all.sec (h k))

def blocks.koszul : blocks Y fun p : Finset σ × ν => g p.2 + #p.1 • h p.2 :=
  ⟨(koszulBlocks x).map ((Pi.constRingHom I _).comp (Subring.center Y.Ring).subtype), fun p q _ =>
    koszulBlocks_mem x p q (G := (Y.all.sec _).comap (Subring.center Y.Ring).subtype.toAddMonoidHom) fun e c i => by
      change (x p.2 i).1 ∈ Y.all.sec ↑(g p.2 + #p.1 • h p.2 - (g q.2 + #q.1 • h q.2))
      rw [← e, c, succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact m _ i⟩

theorem blocks.koszul_sq : blocks.koszul g h x m * blocks.koszul g h x m = 0 :=
  Subtype.ext <| (Matrix.map_mul ..).symm.trans (by rw [koszulBlocks_sq]; rfl)

theorem blocks.lies_koszul : Lies ∅ (blocks.koszul g h x m).1 := .of_fixed fun f => Matrix.ext fun _ _ => funext₂ fun _ n =>
  have k (z : Subring.center Y.Ring) : f • z.1 n = z.1 n :=
    let ⟨θ, u, _, e⟩ := OpField.swaps f ∅ z.1 Set.countable_empty nofun
    u.mul_left_injective ((e n).symm.trans (congrFun (Subring.mem_center_iff.1 z.2 fun _ => θ) n))
  k _

end

end FormsAsCovers.Summit.Prime
