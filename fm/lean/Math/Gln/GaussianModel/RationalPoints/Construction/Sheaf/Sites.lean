import Gln.GaussianModel.Foundations.Sites.Main
import Gln.GaussianModel.Foundations.Classes.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Vars
open Lin.Sub Filter Topology Finset
variable {L L' : Lin} [Tensor L] [Ranked L'] {ι κ : Type} [Finite ι] [Finite κ] {P P' : Class L} {A X : L.Sub ι} {Q Q' D : L.Sub Unit} {S T : Set Site} {η : ℝ}

theorem closed_equalizer (φ : PartialRankEmbedding P L') (ψ : PartialRankEmbedding P' L') (h : P.Closed) (h' : P'.Closed) : (φ.equalizer ψ.toPHom).Closed := fun ι _ =>
  IsClosed.isClosed_eq ((h ι).inter (h' ι)) (φ.continuousOn.mono Set.inter_subset_left) (ψ.continuousOn.mono Set.inter_subset_right)

def moved (P : Class L) (S T : Set Site) : Class L where
  Mem X := ∀ᶠ R in Site.large, ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → Disjoint T (g '' R) → P (perm g X)
  top := by simp
  inf h k := (h.and k).mono fun _ h g f d => by simpa using P.inf (h.1 g f d) (h.2 g f d)
  map h := h.mono fun _ h g f d => by simpa using P.map (h g f d)
  comap h := h.mono fun _ h g f d => by simpa using P.comap (h g f d)

theorem closed_moved (h : P.Closed) : (moved P S T).Closed := fun _ _ => IsSeqClosed.isClosed fun Y _ m t => by
  have k (n) : ∀ᶠ R in Site.large, ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → Disjoint T (g '' R) → P (perm g (Y n)) := m n
  exact (eventually_countable_forall.2 k).mono fun _ k g f d => h.of_tendsto (((perm g).continuous.tendsto _).comp t) (.of_forall fun n => k n g f d)

theorem moved_of (h : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → On Tᶜ (perm g X) → P (perm g X)) : moved P S T X :=
  (eventually_on X).mono fun _ o g f d => h g f (On.compl (On.image o g) d)

theorem of_moved (s : S.Countable) (t : T.Countable) (d : Disjoint S T) (o : On Tᶜ X) (h : moved P S T X) : P X := by
  obtain ⟨R, r, h⟩ := Site.exists_large h
  obtain ⟨U, l, u, o⟩ := On.exists_countable o
  obtain ⟨g, f, k⟩ := exists_copy (s.union u) (r.mono Set.sdiff_subset) t (Set.disjoint_sdiff_right (t := R))
  refine On.fixed o (fun a m => f a (.inr m)) ▸ h g (fun a m => f a (.inl m)) (Set.disjoint_right.2 ?_)
  rintro _ ⟨a, m, rfl⟩
  by_cases n : a ∈ S ∪ U
  · rw [f a n]; exact n.elim (Set.disjoint_left.1 d ·) (l ·)
  · exact Set.disjoint_right.1 k ⟨a, ⟨m, n⟩, rfl⟩

theorem on_compl_perm {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) (o : On Sᶜ X) : On Sᶜ (perm g X) := by
  simpa only [g.image_compl, Site.image_of_fix f] using On.image o g

theorem sup_inf_pow_eq (i : Indep A D) (j : Indep A Q) : (D.pow ι ⊔ A) ⊓ Q.pow ι = (D ⊓ Q).pow ι ⊔ A ⊓ Q.pow ι := by
  refine (eq_of_le_of_rk_le (by rw [pow_inf]; order) ?_).symm
  have a := rk_sup_add_inf (D.pow ι ⊔ A) (Q.pow ι)
  rw [sup_comm (D.pow ι), sup_assoc, ← pow_sup, rk_sup_pow (i.sup_right j), rk_sup_pow i, rk_pow, eq_sub_of_add_eq (rk_sup_add_inf D Q)] at a
  rw [rk_layer_pow j (i.inf_right j) inf_le_right, sup_comm]
  linarith

variable {K : L.Sub (ι ⊕ κ)}

theorem sumElim_mem_pow {x : ι → L.M} {y : κ → L.M} : Sum.elim x y ∈ Q.pow (ι ⊕ κ) ↔ x ∈ Q.pow ι ∧ y ∈ Q.pow κ := by simp

theorem relImage_sup_pow (i : Indep K Q) (j : Indep K D) (l : A ≤ Q.pow ι) (k : (Q ⊓ D).pow ι ≤ A) :
    K.relImage (A ⊔ D.pow ι) ⊓ Q.pow κ = K.relImage A ⊓ Q.pow κ := by
  refine le_antisymm (fun y h => ?_) (by gcongr; exact le_sup_left)
  obtain ⟨h, q⟩ := mem_inf.1 h
  obtain ⟨_, h, r⟩ := mem_relImage.1 h
  obtain ⟨a, ha, d, hd, rfl⟩ := Lin.Sub.mem_sup.1 h
  have : Sum.elim a y ∈ (D.pow _ ⊔ K) ⊓ Q.pow _ := mem_inf.2 ⟨Lin.Sub.mem_sup.2
    ⟨Sum.elim (-d) 0, sumElim_mem_pow.2 ⟨neg_mem hd, zero_mem _⟩, _, r, by ext (_ | _) <;> simp⟩, sumElim_mem_pow.2 ⟨l ha, q⟩⟩
  rw [sup_inf_pow_eq j i] at this
  obtain ⟨u, hu, v, hv, e⟩ := Lin.Sub.mem_sup.1 this
  have : Mat.snd.app u ∈ K.map .snd ⊓ (D ⊓ Q).pow κ := mem_inf.2 ⟨Lin.Sub.mem_map.2 ⟨_, sub_mem (H := K) r (mem_inf.1 hv).1,
    funext fun b => by simpa [sub_eq_iff_eq_add] using (congrFun e (.inr b)).symm⟩, pow_le_comap _ Mat.snd hu⟩
  rw [← map_inf_pow (j.inf_right i)] at this
  obtain ⟨t, ht, f⟩ := Lin.Sub.mem_map.1 this
  refine mem_inf.2 ⟨mem_relImage.2 ⟨a + Mat.fst.app (t - u), add_mem ha (k (inf_comm D Q ▸ pow_le_comap _ Mat.fst (sub_mem (mem_inf.1 ht).2 hu))), ?_⟩, q⟩
  obtain rfl := eq_sub_of_add_eq' e
  rw [Lin.Sub.Rel]
  convert add_mem (mem_inf.1 hv).1 (mem_inf.1 ht).1 using 1
  ext (b | b)
  · simp; abel
  · simp [show t (.inr b) = u (.inr b) by simpa using congrFun f b]

theorem relImage_inf_pow (i : Indep K Q) (j : Indep A Q) : K.relImage (A ⊓ Q.pow ι) ⊓ Q.pow κ = K.relImage A ⊓ Q.pow κ := by
  refine le_antisymm (by gcongr; exact inf_le_left) (le_inf ?_ inf_le_right)
  rw [relImage, ← map_inf_pow (by indep), relImage, Lin.Sub.comap_inf]
  have := pow_le_comap Q (Mat.fst : Mat (ι ⊕ κ) ι)
  exact Lin.Sub.map_mono _ (by order)

structure Split (S : Set Site) (Q : L.Sub Unit) (N X : L.Sub ι) : Prop where
  on : On Sᶜ N
  le : N ≤ X
  le_sup : X ≤ N ⊔ Q.pow ι

namespace Split
variable {N N' X' : L.Sub ι}

theorem refl (o : On Sᶜ N) : Split S Q N N := ⟨o, le_rfl, le_sup_left⟩
theorem of_le (l : X ≤ Q.pow ι) : Split S Q ⊥ X := ⟨Class.bot _, bot_le, by simpa⟩

variable (h : Split S Q N X)
include h

theorem eq : N ⊔ X ⊓ Q.pow ι = X := by rw [inf_comm, ← sup_inf_assoc_of_le _ h.le, inf_eq_right.2 h.le_sup]

protected theorem map (f : Mat ι κ) : Split S Q (N.map f) (X.map f) :=
  ⟨Class.map _ h.on, Lin.Sub.map_mono f h.le, by grw [h.le_sup, Lin.Sub.map_sup, map_le_iff.2 (pow_le_comap Q f)]⟩

variable (o : On S Q)
include o

theorem indep : Indep N Q := (On.indep_compl o h.on).symm

protected theorem inf (k : Split S Q N' X') : Split S Q (N ⊓ N') (X ⊓ X') :=
  ⟨Class.inf _ h.on k.on, inf_le_inf h.le k.le, inf_sup_pow (h.indep o) (k.indep o) ▸ inf_le_inf h.le_sup k.le_sup⟩

protected theorem comap (f : Mat κ ι) : Split S Q (N.comap f) (X.comap f) :=
  ⟨Class.comap _ h.on, Lin.Sub.comap_mono f h.le, comap_sup_pow (h.indep o) f ▸ Lin.Sub.comap_mono f h.le_sup⟩

theorem map_inf (f : Mat ι κ) : X.map f ⊓ Q.pow κ = (X ⊓ Q.pow ι).map f := by
  conv_lhs => rw [← h.eq, Lin.Sub.map_sup, sup_comm]
  rw [sup_inf_assoc_of_le _ (map_le_iff.2 (inf_le_of_right_le (pow_le_comap Q f))), ← map_inf_pow (h.indep o), sup_eq_left]
  grw [h.le]

theorem rk_eq : rk X = rk (X ⊓ Q.pow ι) + rk N * (1 - rk Q) := by
  have := rk_sup_add_inf N (X ⊓ Q.pow ι)
  rw [h.eq, ← inf_assoc, inf_eq_left.2 h.le, rk_inf_pow (h.indep o)] at this
  linarith

end Split

def splits (o : On S Q) : Class L :=
  ⟨fun X => ∃ N, Split S Q N X, ⟨_, .refl (Class.top _)⟩, fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.inf o k⟩, fun ⟨_, h⟩ => ⟨_, h.map _⟩, fun ⟨_, h⟩ => ⟨_, h.comap o _⟩⟩

theorem exists_near (n : S.Countable) (p : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → P (perm g X)) (q' : On Sᶜ Q') (q : On Sᶜ Q) (l : Q' < Q)
    (i' : Indep Q' A) (i : Indep Q A) (d : dist X (A ⊓ Q.pow ι ⊔ Q'.pow ι) < η * (rk Q - rk Q')) : ∃ Y, P Y ∧ dist Y A < η := by
  obtain ⟨R, T, cR, cT, dRT, oA, o⟩ := (show Indep A (Q.prod Q') by have := i.symm; have := i'.symm; indep).exists_countable
  have oQ : On (T \ S) Q := On.inter (by simpa using (On T).map (f := .fst) o) q
  have oQ' : On (T \ S) Q' := On.inter (by simpa using (On T).map (f := .snd) o) q'
  replace oA : On (S ∪ R) A := On.inr oA
  obtain ⟨g, c, -⟩ := exists_copies ℕ (n.union cR) (cT.mono Set.sdiff_subset) n (T := T \ S)
    (Set.disjoint_union_left.2 ⟨Set.disjoint_sdiff_right, dRT.mono_right Set.sdiff_subset⟩)
  set B := A ⊓ Q.pow ι ⊔ Q'.pow ι
  have near {j a r b : ℕ} (h0 : 0 < r) (ha : a ≤ r) (hb : r ≤ b) (hj : r ≤ j) : dist (sorted (fun a => perm (g a) B) j r) A ≤
      Nat.card ι * binTail (rk Q') j a + rk A * (1 - binTail (rk Q) j b) := by
    simp only [B, Hom.map_sup, Hom.map_inf, Lax.map_pow, On.fixed oA (c.fix _), dist_eq_excess_add_excess]
    rw [← c.rk_sorted oQ, ← c.rk_sorted oQ']
    have := rk_nonneg A
    grw [← sorted_antitone _ j ha, sorted_antitone _ j hb, ← rk_pow]
    gcongr
    · grw [sorted_mono (Y := fun a => A ⊔ (perm (g a) Q').pow ι) fun _ _ => by order,
        sorted_sup_pow (fun a _ => c.indep_shared oA oQ' a) hj, excess_sup_le₂, excess_self₃, zero_add, excess_le_rk₂]
    · rw [← exc_pow_eq_rk_mul_one_sub (.symm (.sorted fun a _ => (c.indep_shared oA oQ a).symm))]
      refine (excess_mono₃ le_rfl (sorted_mono (fun _ _ => le_sup_left) _)).trans ?_
      grw [sorted_inf_pow (fun a _ => c.indep_shared oA oQ a) h0, excess_inf_le₂, excess_self₃, zero_add]
  have gap := sub_pos.2 (rk_strictMono l)
  obtain ⟨δ, ⟨h₁, h₂⟩, (pos : 0 < δ)⟩ := (Eventually.and (f := 𝓝[>] (0 : ℝ)) (nhdsWithin_le_nhds <| Eventually.and
    (continuousAt_const.eventually_lt (g := fun δ : ℝ => (η - δ) * (rk Q - rk Q' - 3 * δ)) (by fun_prop) (by simpa using d))
    (eventually_lt_nhds (show 0 < (rk Q - rk Q') / 3 by positivity))) eventually_mem_nhdsWithin).exists
  have q0 := rk_nonneg Q'
  have lim := (tendsto_binTail_one (rk_nonneg Q) (rk_le_one Q) (sub_lt_self _ pos) (k := fun j => ⌊(rk Q - δ) * j⌋₊)
    (.of_forall fun j => (Nat.floor_le (mul_nonneg (by linarith) j.cast_nonneg)).trans (by linarith))).const_sub 1
  have lim' := tendsto_binTail_zero q0 (rk_le_one Q') (lt_add_of_pos_right _ pos) (.of_forall fun j => Nat.le_ceil ((rk Q' + δ) * j))
  obtain ⟨j, small, large⟩ := ((((lim'.const_mul (Nat.card ι : ℝ)).add (lim.const_mul (rk A))).eventually_lt_const (u := δ) (by simpa)).and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually_ge_atTop 2)).exists
  set a := ⌈(rk Q' + δ) * j⌉₊
  set b := ⌊(rk Q - δ) * j⌋₊
  have j0 : (0 : ℝ) < j := pos_of_mul_pos_right (by linarith) pos.le
  have len : (rk Q - rk Q' - 3 * δ) * j ≤ b - a := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (rk Q' + δ) * j by positivity), Nat.lt_floor_add_one ((rk Q - δ) * j)]
  have ab : a ≤ b := Nat.cast_le (α := ℝ).1 (by nlinarith)
  have bj : b ≤ j := Nat.floor_le_of_le (by nlinarith [rk_le_one Q])
  obtain ⟨r, m, h⟩ : ∃ r ∈ Ico a b, dist (sorted (fun a => perm (g a) X) j (r + 1)) (sorted (fun a => perm (g a) B) j (r + 1)) < η - δ := by
    refine exists_lt_of_sum_lt (((sum_le_sum_of_subset_of_nonneg (by grind) fun _ _ _ => dist_nonneg).trans (sum_dist_sorted_le _ _ j)).trans_lt ?_)
    have : 0 < η - δ := pos_of_mul_pos_left (dist_nonneg.trans_lt h₁) (by linarith)
    simp only [Emb.dist_eq, sum_const, card_range, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub ab]
    nlinarith
  rw [mem_Ico] at m
  refine ⟨sorted (fun a => perm (g a) X) j (r + 1), P.sorted fun a _ => p _ fun s m => c.fix a s (.inl m), ?_⟩
  grw [dist_triangle _ (sorted (fun a => perm (g a) B) j (r + 1)), near (a := a) (b := b) r.succ_pos (by omega) (by omega) (by omega)]
  linarith

end GaussianFoundations.Points.Construction.Vars
