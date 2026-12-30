import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.WeakModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestsOfLimits

noncomputable section

namespace FormsAsCovers.Summit.Prime.Ground.SplitsAt
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)

variable {B : Ground} {I α β : Type} [Countable I] [Fintype α] [Fintype β] {𝒰 : Ultrafilter I} (h : B.SplitsAt 𝒰) {S T U : Set Site} {x w : UltraPower B.E 𝒰}

theorem exists_off {X : Type} [MulAction Laurent.Sym X] [Nominal X] (a : X) (l : Lies Uᶜ x) (u : U.Countable) : ∃ g : Laurent.Sym, g • x = x ∧ Lies Uᶜ (g • a) :=
  let ⟨S, sub, s, l⟩ := l.exists_countable
  let ⟨V, v, o⟩ := exists_lies a; let ⟨b, d⟩ := Site.exists_disjoint (v.mono (Set.sdiff_subset (t := S))) (s.union u)
  let ⟨g, f, k⟩ := Site.exists_glue₂ s (v.mono (Set.sdiff_subset (t := S))) 1 b Set.disjoint_sdiff_right (by simpa using d.mono_left Set.subset_union_left)
  ⟨g, l.fixed f, (o.image g).mono (Set.image_subset_iff.2 fun t m n => (em (t ∈ S)).elim (fun i => sub i (by rwa [f t i] at n)) fun i =>
    Set.disjoint_left.1 d (.inr n) ⟨t, ⟨m, i⟩, (k t ⟨m, i⟩).symm⟩)⟩

theorem le_of_split {μ : B.seqs I → ℝ} (s : T.Countable) (mem : ∀ q, μ q ∈ Set.Icc 0 ‖B.generic 𝒰 q‖)
    (split : ∀ {q b : B.seqs I}, B.generic 𝒰 (b * b) = B.generic 𝒰 b → Lies Tᶜ b.1 → Commute q b → μ q = μ (q * b) + μ (q * (1 - b)))
    (inv : ∀ {g : Laurent.Sym} q, (∀ t ∈ T, g t = t) → μ (copy g q) = μ q) {b : B.seqs I} (i : B.generic 𝒰 (b * b) = B.generic 𝒰 b) (o : Lies Tᶜ b.1) : μ b ≤ ‖B.generic 𝒰 b‖ * μ 1 := by
  have comm {S} {q b : B.seqs I} (k : Lies S q.1) (o : Lies Sᶜ b.1) : Commute q b := Subtype.ext (funext fun i => Apart.commute ⟨S, k.apply i, o.apply i⟩)
  have key {ε β : ℝ} (p : 0 < ε) (n : ℕ) : ∀ {S} {q b : B.seqs I} (t : ℝ), S.Countable → T ⊆ S → Lies S q.1 → Lies Sᶜ b.1 → B.generic 𝒰 (b * b) = B.generic 𝒰 b → ‖B.generic 𝒰 b‖ = β →
      t * μ q + n * (μ (q * b) - β * μ q) ≤ ‖B.generic 𝒰 q‖ * (ε * (t ^ 2 + n) + ε⁻¹) := by
    induction n with
    | zero =>
      intro _ q _ t _ _ _ _ _ _
      simpa [mul_comm] using mul_le_mul (show t ≤ ε * t ^ 2 + ε⁻¹ by field_simp; nlinarith [sq_nonneg (ε * t - 1 / 2)])
        (mem q).2 (mem q).1 (by positivity)
    | succ n ih =>
      intro S q b t s l k o i r
      obtain ⟨V, -, v, on⟩ := o.exists_countable
      obtain ⟨g, f, far⟩ : ∃ g : Laurent.Sym, (∀ t ∈ S, g t = t) ∧ Lies (S ∪ V)ᶜ (g • b.1) := by
        obtain ⟨W, sub, c, o⟩ := o.exists_countable
        obtain ⟨e, d⟩ := Site.exists_disjoint c (s.union v)
        obtain ⟨g, x, y⟩ := Site.exists_glue₂ s c 1 e (Set.subset_compl_iff_disjoint_left.1 sub) (by simpa using d.mono_left Set.subset_union_left)
        exact ⟨g, x, o.congr y ▸ (o.image e).mono d.subset_compl_left⟩
      have moved a : B.generic 𝒰 (copy g a) = g • B.generic 𝒰 a := (UltraPower.smul_mk ..).symm
      have one {S} (o : Lies S b.1) : Lies S (1 - b).1 := lies_pi.2 fun i => (lying B.E _).sub_mem (x := 1) (y := b.1 i) (one_mem _) (o.apply i)
      replace ih {a : B.seqs I} (on : Lies V a.1) t := ih (q := q * a) (b := copy g b) t (s.union v) (l.trans Set.subset_union_left)
        (lies_pi.2 fun i => (lying B.E _).mul_mem (x := q.1 i) (y := a.1 i) ((k.apply i).mono Set.subset_union_left) ((on.apply i).mono Set.subset_union_right))
        far (by rw [map_mul, moved, ← smul_mul', ← map_mul, i]) (by rw [moved, rank_smul, r])
      have rank {a : B.seqs I} (o : Lies Sᶜ a.1) : ‖B.generic 𝒰 (q * a)‖ = ‖B.generic 𝒰 q‖ * ‖B.generic 𝒰 a‖ := by
        rw [map_mul]; exact Apart.rank_mul ⟨S, UltraPower.lies_mk 𝒰 k.apply, UltraPower.lies_mk 𝒰 o.apply⟩
      have x := ih on (t + 1 - β); have y := ih (one on) (t - β); have e := comm (on.mono Set.subset_union_right) (b := copy g b) far
      have z := split i (o.mono (Set.compl_subset_compl.2 l)) ((comm k o).mul_left e.symm)
      rw [e.symm.right_comm, ((Commute.one_right _).sub_right e.symm).right_comm, show μ (q * copy g b) = μ (q * b) from
        (congrArg μ (Subtype.ext ((congrArg (· * g • b.1) (k.fixed f).symm).trans (smul_mul' g q.1 b.1).symm))).trans (inv (q * b) fun t m => f t (l m))] at z
      rw [rank o, r] at x; rw [rank (one o), map_sub, RingHom.map_one, rank_one_sub (map_mul (B.generic 𝒰) b b ▸ i), r] at y
      rw [split i (o.mono (Set.compl_subset_compl.2 l)) (comm k o)]; push_cast
      linear_combination x + y + n * z + ‖B.generic 𝒰 q‖ * ε * (by nlinarith [sq_nonneg (β - 1 / 2)] : β * (1 - β) ≤ 1)
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨n, big⟩ := exists_nat_gt ((ε / 2)⁻¹ / (ε / 2))
  have := key (half_pos p) n (q := 1) 0 s subset_rfl (.of_fixed smul_one) o i rfl
  rw [div_lt_iff₀ (half_pos p)] at big; rw [one_mul, RingHom.map_one, norm_one] at this
  nlinarith [inv_pos.2 (half_pos p)]

include h

theorem exists_space (l : Lies Uᶜ x) (u : U.Countable) : ∃ a : B.seqs I, Lies Uᶜ a.1 ∧ B.generic 𝒰 (a * a) = B.generic 𝒰 a ∧
    (x * B.generic 𝒰 a = 0 ∧ ‖1 - B.generic 𝒰 a‖ ≤ ‖x‖) ∧ ∀ (c : B.Cell 𝒰) m, (c.ρ m a).range = c.space x m := by
  obtain ⟨a, off, z, r⟩ : ∃ a : B.seqs I, Lies Uᶜ a.1 ∧ x * B.generic 𝒰 a = 0 ∧ ‖1 - B.generic 𝒰 a‖ ≤ ‖x‖ := by
    obtain ⟨a, z, r⟩ := (h x).1
    obtain ⟨g, f, o⟩ := exists_off a.1 l u
    refine ⟨copy g a, o, ?_⟩
    rw [show B.generic 𝒰 (copy g a) = g • UltraPower.mk 𝒰 a.1 from (UltraPower.smul_mk ..).symm]
    exact ⟨by rw [← f, ← smul_mul', z, smul_zero], by rwa [← smul_one g, ← smul_sub, rank_smul]⟩
  have fix b (e : x * B.generic 𝒰 b = 0) : B.generic 𝒰 (a * b) = B.generic 𝒰 b := by
    have := norm_frobenius x (1 - B.generic 𝒰 a) (B.generic 𝒰 b)
    rw [mul_one_sub, z, sub_zero, e, norm_zero, one_sub_mul, ← map_mul] at this
    exact (eq_of_norm_sub_le_zero (by linarith)).symm
  exact ⟨a, off, fix a z, ⟨z, r⟩, fun c m => (Cell.space_le.1 le_rfl a z).antisymm (Cell.space_le.2 fun b e => by
    rw [← h.loc_mk b, ← generic_apply, ← fix b e, generic_apply, h.loc_mk, map_mul, ← img_range]; exact img_le_range)⟩

theorem idem {a : B.seqs I} (e : B.generic 𝒰 (a * a) = B.generic 𝒰 a) (c : B.Cell 𝒰) (m) : c.ρ m a * c.ρ m a = c.ρ m a := by
  rw [← map_mul, ← h.loc_mk, ← h.loc_mk]; exact congrArg _ e

theorem exists_fold {x : Matrix α β (UltraPower B.E 𝒰)} (loc : ∀ i j, B.IsLocal (x i j) ∧ Lies Tᶜ (x i j)) (s : S.Countable) (sub : T ⊆ S) : ∃ (k : ℕ) (z : _), B.IsLocal z ∧ Lies Tᶜ z ∧
    ∀ (c : B.Cell 𝒰) m ⦃e f⦄, Lies (.range odd ∪ even '' S) e → Lies (.range odd ∪ even '' S) f → QuaternionForms.Mx.rk (x.map (e * c.loc m · * f)) = (k + 1) * ‖e * c.loc m z * f‖ := by
  classical
  obtain e | ⟨⟨p⟩⟩ := isEmpty_or_nonempty (α × β)
  · exact ⟨0, 0, h.ring.zero_mem, .of_fixed smul_zero, fun c m _ _ _ _ => by
      rw [show c.loc m 0 = 0 from (h.loc c m).map_zero, QuaternionForms.Mx.rk_eq_zero.2 (Matrix.ext fun i j => e.elim (i, j))]; simp⟩
  have := Nonempty.intro p
  obtain ⟨K, _, j, mem⟩ := B.matrix
  obtain ⟨V, -, v, l⟩ := (Nominal.lies fun i j => x i j).exists_countable
  obtain ⟨E, U, u, few, d, o⟩ := FormsAsCovers.Hall.exists_units (α × β) K (v.union s)
  let φ := ((Pi.constRingHom I _).comp j.toRingHom).codRestrict (B.seqs I) fun x => B.mem_seqs.2 fun _ => B.le (mem x)
  replace o a b : Lies U (φ (E a b)).1 := lies_pi.2 fun _ => j.lies_iff.2 (o a b)
  have o' a b := UltraPower.lies_mk 𝒰 (o a b).apply
  let y (a b : α × β) : h.ring := ⟨_, h.isLocal (φ (E a b))⟩; let t (a b : α × β) : h.ring := ⟨_, (loc a.1 b.2).1⟩
  refine ⟨Fintype.card (α × β) - 1, _, (∑ a, ∑ b, y a b * t a b).2, ?_, fun c m e f p q => ?_⟩
  · push_cast
    exact sum_mem (S := lying _ Tᶜ) fun a _ => sum_mem fun b _ => mul_mem ((o' a b).mono (d.mono_left (sub.trans Set.subset_union_right)).subset_compl_left) (loc ..).2
  have comm {e} (l : Lies (.range odd ∪ even '' S) e) a b : Commute (c.ρ m (φ (E a b))) e := (((c.const m (a := φ (E a b)) fun _ => mem _).inter
    (Weak.lies_of_spare few fun g f => (c.smul m g ((o a b).fixed f).symm).symm)).apart l (Set.disjoint_left.2 (by
      rintro _ ⟨⟨t, rfl⟩, n⟩ k; exact Set.disjoint_left.1 d (.inr (by simpa using k)) (show t ∈ U by simpa using n)))).commute
  have val a b : h.loc c m (y a b) = c.ρ m (φ (E a b)) := h.loc_mk _
  let N : Matrix (α × β) (α × β) _ := (x.map (e * c.loc m · * f)).submatrix Prod.fst Prod.snd
  refine ((QuaternionForms.Mx.rk_submatrix_le N (·, this.some.2) (this.some.1, ·)).antisymm (QuaternionForms.Mx.rk_submatrix_le (x.map (e * c.loc m · * f)) ..)).trans
    ((rk_fold ((u.map φ).map (c.ρ m)) N fun a b i k => ((comm p a b).mul_right (val a b ▸ Commute.map (x := y a b) (y := t i k)
      (Subtype.ext (((l.apply i.1).apply k.2).apart (o' a b) (d.mono_left Set.subset_union_left)).commute.symm) (h.loc c m))).mul_right (comm q a b)).trans ?_)
  change _ = _ * ‖e * h.loc c m _ * f‖
  simp only [Nat.cast_pred Fintype.card_pos, sub_add_cancel, map_sum, map_mul, val, mul_sum, sum_mul, mul_assoc, ← (comm p _ _).left_comm, N]; rfl

theorem norm_spectator (c : B.Cell 𝒰) (m) (loc : B.IsLocal w) {b : B.seqs I} (i : B.generic 𝒰 (b * b) = B.generic 𝒰 b) (s : S.Countable) (l : Lies S w) (o : Lies Sᶜ b.1) :
    ‖c.loc m w * c.ρ m b‖ = ‖B.generic 𝒰 b‖ * ‖c.loc m w‖ := by
  let μ q := ‖c.loc m w * c.ρ m q‖
  have comm {S} {q b : B.seqs I} (k : Lies S q.1) (o : Lies Sᶜ b.1) : Commute q b := Subtype.ext (funext fun i => Apart.commute ⟨S, k.apply i, o.apply i⟩)
  have split {S} {q b : B.seqs I} (i : B.generic 𝒰 (b * b) = B.generic 𝒰 b) (l : Lies S w) (o : Lies Sᶜ b.1) (k : Commute q b) : μ q = μ (q * b) + μ (q * (1 - b)) := by
    have k := (h.loc_mk (c := c) (m := m) b ▸ Commute.map (x := (⟨w, loc⟩ : h.ring)) (y := ⟨_, h.isLocal b⟩) (Subtype.ext (Apart.commute ⟨S, l, UltraPower.lies_mk 𝒰 o.apply⟩)) (h.loc c m) :
      Commute (c.loc m w) (c.ρ m b)).mul_left (k.map (c.ρ m))
    replace i := h.idem i c m
    simp only [μ, map_mul, map_sub, RingHom.map_one, ← mul_assoc]
    generalize c.loc m w * c.ρ m q = y, c.ρ m b = p at k i
    rw [← rank_add_of_blocks (e := p) (f := p) (by rw [← k.left_comm, i]) (by rw [← k.left_comm]; simp [mul_sub, i]) (by rw [mul_assoc, i]) (by simp [mul_assoc, sub_mul, i])]; simp [mul_sub]
  suffices ∀ {b : B.seqs I}, B.generic 𝒰 (b * b) = B.generic 𝒰 b → Lies Sᶜ b.1 → μ b ≤ ‖B.generic 𝒰 b‖ * μ 1 by
    have x := this i o; have z := split i l o (.one_left b)
    rw [map_mul] at i
    have y := @this (1 - b) (by simp only [map_mul, map_sub, RingHom.map_one]; exact IsIdempotentElem.one_sub i) (lies_pi.2 fun i => (lying B.E _).sub_mem (x := 1) (y := b.1 i) (one_mem _) (o.apply i))
    rw [map_sub, RingHom.map_one, rank_one_sub i] at y
    simp only [μ, one_mul, RingHom.map_one, mul_one] at x y z; linarith
  exact le_of_split s (fun q => ⟨norm_nonneg _, (rank_mul_le_right ..).trans ((h.specialises c m).le q)⟩) (split · l) fun {g} q f => by
    rw [← rank_smul (spare g) (_ * c.ρ m q), smul_mul', ← loc.loc_smul, l.fixed f, c.smul m g (a := q) (b := copy g q) rfl]

theorem rk_spectator (c : B.Cell 𝒰) (m) (loc : B.IsLocal w) (u : U.Countable) (o : Lies Uᶜ w) (l : Lies Uᶜ x) {z} (k : Lies U z) :
    rk (img (c.loc m w) (c.space x m ⊓ c.space z m)) = rk (c.space z m) * rk (img (c.loc m w) (c.space x m)) := by
  obtain ⟨a, off, i, -, r⟩ := h.exists_space l u
  obtain ⟨S, sub, s, on⟩ := (lies_prod.2 ⟨o, off⟩).exists_countable
  obtain ⟨o, on⟩ := lies_prod.1 on
  obtain ⟨b, far, j, -, t⟩ := h.exists_space (k.mono (Set.subset_compl_comm.1 sub)) s
  have one := h.norm_spectator c m h.ring.one_mem j s (.of_fixed smul_one) far
  rw [show c.loc m 1 = 1 from (h.loc c m).map_one, one_mul, norm_one, mul_one] at one
  rw [← r, ← t, ← range_mul_idem (h.idem i c m) (h.idem j c m) (Commute.map (x := a) (y := b) (Subtype.ext (funext fun i => Apart.commute ⟨S, on.apply i, far.apply i⟩)) _)]
  simp only [img_range, Op.rk_range, ← mul_assoc, one, show c.loc m w * c.ρ m a = c.loc m (w * B.generic 𝒰 a) from h.loc_mk (c := c) a ▸ (map_mul (h.loc c m) ⟨w, loc⟩ ⟨_, h.isLocal a⟩).symm]
  exact h.norm_spectator c m (h.ring.mul_mem loc (h.isLocal a)) j s ((lying _ _).mul_mem o (UltraPower.lies_mk 𝒰 on.apply)) far

variable {c c' : B.Cell 𝒰} {Z Z' : c.Sub}

theorem excess_piece_eq_mul_rk (k : c.IsPiece U Z Z' c') (l : Lies Uᶜ x) : ∀ᶠ m in hyperfilter ℕ, ∀ ⦃w⦄, B.IsLocal w → Lies Uᶜ w → Keeps (c.loc m w) (c.space x m) →
    exc (img (c.loc m w) (c.space x m ⊓ Z' m)) (c.space x m ⊓ Z m) = exc (Z' m) (Z m) * rk (img (c'.loc m w) (c'.space x m)) := k.hom.mono fun m ⟨f, base, rule⟩ w loc o keeps => by
  obtain ⟨a, off, i, -, range⟩ := h.exists_space l k.1
  have inter {Z} (s : c.IsSub U Z) : (c.ρ m a).range ⊓ Z m = img (c.ρ m a) (Z m) := le_antisymm
    (fun v n => by rw [Lin.Sub.mem_inf] at n; exact mem_img.2 ⟨v (), n.2, (Op.mem_range_idem (h.idem i c m)).1 n.1⟩) (le_inf img_le_range (s.keeps' off m))
  rw [excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 ((img_mono inf_le_left).trans keeps), ← excess_eq_rank_sub_rank_inf₂, ← range, ← range, inter k.right, ← Tuples.img_mul, img_range, Op.rk_range]
  have mul (c : B.Cell 𝒰) : c.loc m w * c.ρ m a = c.loc m (w * B.generic 𝒰 a) := h.loc_mk (c := c) a ▸ (map_mul (h.loc c m) ⟨w, loc⟩ ⟨_, h.isLocal a⟩).symm
  replace loc : B.IsLocal (w * B.generic 𝒰 a) := h.ring.mul_mem loc (h.isLocal a)
  replace o : Lies Uᶜ (w * B.generic 𝒰 a) := (lying _ _).mul_mem o (UltraPower.lies_mk 𝒰 off.apply)
  rw [mul, mul]; generalize w * B.generic 𝒰 a = w at loc o
  obtain ⟨rank, mul⟩ := rule _ (k.left.keeps_loc k.1 loc o m) (k.right.keeps_loc k.1 loc o m)
  refine rank.trans (congrArg (exc (Z' m) (Z m) * ‖·‖) ?_)
  obtain ⟨n, p, q, t, e, s⟩ := (loc.takes c' m).full
  obtain ⟨g, fix, far⟩ := exists_off (fun j => ((p j).1, (q j).1)) o k.1
  replace far j := lies_prod.1 (far.apply j)
  replace e j : w * B.generic 𝒰 (copy g (q j)) = B.generic 𝒰 (copy g (p j)) := by simpa only [smul_mul', fix, generic_apply, UltraPower.smul_mk] using! congrArg (g • ·) (e j)
  replace s := congrArg (spare g • ·) s
  simp only [smul_sum, smul_mul', smul_one, fun j => (c'.smul m g (a := q j) (b := copy g (q j)) rfl).symm] at s
  rw [← mul_one (f _), ← mul_one (c'.loc m w), ← s, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc, (loc.takes c' m).eq (e j), ← base (copy g _) (far j).1, ← base (copy g _) (far j).2, ← mul _ (k.left.keeps' (far j).2 m) (k.right.keeps' (far j).2 m),
    (loc.takes c m).eq (e j)]

end FormsAsCovers.Summit.Prime.Ground.SplitsAt
