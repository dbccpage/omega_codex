import Gln.GaussianModel.MaassForms.RichFields.Hall.AlternatingPaths

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Set Hall
variable {L : Lin} [Tensor L] [Complete L] {ι : Type} [Finite ι] {S R T Q : Set Site} {N N' G : L.Sub Unit} {X J : L.Sub ι}
  {k : SubField L} {r ε : ℝ}

theorem Hall.surplus_le_add (S : Set Site) (c : ℝ) (K K' : L.Sub ι) : surplus S c K ≤ surplus S c K' + exc K K' := by
  rw [surplus]
  linarith [le_surplus (crowd_off (S := S) (c := c) (K := K)) c K', rk_le_rk_add_excess (K ⊓ crowd S c K) (K' ⊓ crowd S c K), excess_inf_right_le K K' (crowd S c K)]

theorem Hall.crowd_perm (g : Equiv.Perm Site) (c : ℝ) (K : L.Sub ι) : perm g (crowd S c K) = crowd (g '' S) c (perm g K) := by
  have := shadow_perm (Shadow.lawSupportedIn_ind K) g Sᶜ
  rw [show img (perm g) (Flag.ind K) = Flag.ind (perm g K) from Flag.map_ind .., g.image_compl] at this
  rw [crowd, crowd, this]; rfl

theorem perm_hallSub (g : Equiv.Perm Site) : perm g (hallSub S N r X J) = hallSub (g '' S) (perm g N) r (perm g X) (perm g J) := by
  simp [hallSub, crowd_perm]

theorem hallRank_perm (g : Equiv.Perm Site) : hallRank (g '' S) (perm g N) r (perm g X) (perm g J) = hallRank S N r X J := by
  simp only [hallRank, ← perm_hallSub, ← Lax.map_pow, ← Hom.map_inf, Emb.excess_hom_eq, Emb.rk_eq]

theorem IsHall.copy {P : Class L} (h : IsHall S Q N G ε P) (g : Equiv.Perm Site) :
    IsHall (g '' S) (g '' Q) (perm g N) (perm g G) ε (P.preimage (perm g⁻¹).toHom) := by
  have off {ι : Type} [Finite ι] {X : L.Sub ι} (x : On (g '' S ∪ g '' Q)ᶜ X) : On (S ∪ Q)ᶜ (perm g⁻¹ X) := by
    rwa [← on_image_perm (g := g), perm_perm_inv, g.image_compl, image_union]
  refine ⟨h.countable.image g, (disjoint_image_iff g.injective).2 h.disjoint, On.image h.on_base g, image_union .. ▸ On.image h.on_sites g,
    by simpa using h.le, fun x => h.off (off x), fun {ι _ X J} x j => ?_⟩
  have := h.hall (J := perm g⁻¹ J) (off x) j
  rw [← hallRank_perm g, ← (perm g).excess_hom_eq] at this
  simpa using this

theorem exists_isHall_of_turn {A : L.Sub (Unit ⊕ Unit)} (h : k.Rich) (s : S.Countable) (c : T.Countable) (d : Disjoint S T) (cR : R.Countable)
    (a : old k A) (p : IsPacking A) (oA : On (S ∪ T) A) (n : k N) (oN : On S N) (oN' : On T N') (near : dist N (turn A N') < ε)
    (lo : 0 ≤ r) (hi : r ≤ rk N) : ∃ Q G P, k G ∧ rk G = r ∧ On (S ∪ Q) G ∧ Disjoint (R ∪ T) Q ∧ IsHall S (T ∪ Q) N G ε P ∧
      ∀ {ι : Type} [Finite ι] {Y : L.Sub ι}, On (S ∪ Q)ᶜ Y → P (turn A Y) := by
  obtain ⟨V, G₀, ⟨v, sub, fresh⟩, g₀, o₀, r₀, bound⟩ := good (t := 1 - (rk N - r)) h a p s (by linarith [rk_le_one N]) (by linarith)
    (sub_pos.2 near) _ (cR.union c)
  obtain ⟨G, g, -, le, rG⟩ := h.exists_between (t := r) k.toClass.bot (k.inf g₀ n) bot_le (by rwa [rk_bot])
    (by linarith [rk_sup_add_inf G₀ N, rk_le_one (G₀ ⊔ N)])
  obtain ⟨π, V', fix, v', d₁, d₂, oG⟩ := exists_perm_fresh v (cR.union c) G
  replace le : perm π G ≤ G₀ ⊓ N := by rwa [← On.fixed (Class.inf _ o₀ (On.mono oN sub)) fix, Emb.le_iff]
  rw [← (perm π).rk_eq] at rG; apply k.perm_mem π at g
  generalize perm π G = G at *
  obtain ⟨φ, same⟩ := exists_emb p
  have still {ι : Type} [Finite ι] {X : L.Sub ι} (x : On (S ∪ (T ∪ (V \ S ∪ V')))ᶜ X) : On Vᶜ X ∧ Indep X A ∧ φ X = X :=
    have i : Indep X A := On.indep x oA (by venn)
    ⟨On.mono x (by venn), i, same X ▸ p.pack_left i⟩
  replace oG : On (S ∪ (V \ S ∪ V')) G := On.mono oG (by venn)
  have oG' : On (S ∪ (T ∪ (V \ S ∪ V'))) G := On.mono oG (by venn)
  refine ⟨V \ S ∪ V', G, (On Vᶜ).image φ.toHom, g, rG, oG, by venn fresh d₂,
    ⟨c.union ((v.mono sdiff_subset).union v'), by venn d d₁ sub, oN, oG', le.trans inf_le_right,
      fun x => ⟨_, (still x).1, (still x).2.2⟩, ?_⟩, fun y => ⟨_, On.mono y (by venn), (same _).symm⟩⟩
  rintro ι _ X _ x ⟨Y, y, rfl⟩
  obtain ⟨oX, iX, eX⟩ := still x
  have oY : On Vᶜ (X ⊓ N'.pow ι ⊓ Y) := Class.inf _ (Class.inf _ oX (Class.pow _ (On.mono oN' (by venn fresh d)))) y
  have e : turn A (X ⊓ N'.pow ι ⊓ Y) = X ⊓ (turn A N').pow ι ⊓ φ Y := by simp [same, eX]
  have b := bound (K := X ⊓ (turn A N').pow ι ⊓ φ Y) ⟨oX, iX, fun _ m => m.1.1,
    e ▸ Class.pack _ (Class.packAlong _ (On.mono oA (by venn fresh))) (Class.left _ (On.inr oY)), _, Class.left _ oY, e⟩
  have iN : Indep X N := On.indep x oN (by venn)
  have iN' : Indep X (turn A N') := On.indep x (Class.pack _ (Class.packAlong _ oA) (Class.left _ (On.inr oN'))) (by venn)
  have far := dist_inf_inf (X ⊓ N.pow ι) (φ Y) (X ⊓ (turn A N').pow ι) (φ Y)
  rw [dist_inf_pow_right iN iN', dist_self, dist_eq_excess_add_excess] at far
  have small : X ⊓ G.pow ι ⊓ φ Y ≤ X ⊓ N.pow ι ⊓ φ Y ⊓ G₀.pow ι := fun _ m =>
    ⟨⟨⟨m.1.1, mem_pow.2 fun i => (le (mem_pow.1 m.1.2 i)).2⟩, m.2⟩, mem_pow.2 fun i => (le (mem_pow.1 m.1.2 i)).1⟩
  rw [rG, hallRank_eq oN (On.mono oX (by simpa)) hi, excess_eq_rank_sub_rank_inf₂, rk_inf_pow (On.indep_compl oG' x).symm, rG]
  rw [sub_sub_cancel] at b
  generalize X ⊓ N.pow ι ⊓ φ Y = K, X ⊓ (turn A N').pow ι ⊓ φ Y = K' at *
  linarith [rk_mono small, surplus_le_add S (rk N - r) K' K, rk_le_rk_add_excess (K ⊓ G₀.pow ι) (K' ⊓ G₀.pow ι), excess_inf_right_le K K' (G₀.pow ι)]

theorem exists_isHall {α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)] {J : ∀ a, L.Sub (ι a)} (h : k.Rich) (s : S.Countable)
    (cR : R.Countable) (n : k N) (oN : On S N) (lo : 0 ≤ r) (hi : r ≤ rk N) (e : 0 < ε) (j : ∀ a, old k (J a)) :
    ∃ Q G P, k G ∧ rk G = r ∧ Disjoint R Q ∧ IsHall S Q N G ε P ∧ ∀ a, On Qᶜ (J a) ∧ ∃ J', P J' ∧ dist (J a) J' < ε := by
  obtain ⟨V, v, oJ⟩ := exists_on_family J
  obtain ⟨σ, d, fix⟩ := exists_exchange s (cR.union v)
  obtain ⟨A, a, off, p, near⟩ := swaps_baseConstants h.swaps σ ((R ∪ V) \ S) ((cR.union v).mono sdiff_subset) (fun x _ => fix x (by grind))
    ((old k).perm_mem σ⁻¹ (Class.prod _ (le_baseConstantPart n) (Class.sigma _ j))) ε e
  obtain ⟨φ, same⟩ := exists_emb p
  obtain ⟨T, l, c, oA⟩ := On.exists_countable off
  have := Fintype.ofFinite α
  simp only [same, perm_perm_inv, Lax.map_prod, Lax.map_sigma, dist_prod, dist_sigma] at near
  obtain ⟨Q, G, P, g, rG, -, dQ, hall, mem⟩ := exists_isHall_of_turn (T := T \ S ∪ σ ⁻¹' S) (N' := perm σ⁻¹ N) (ε := ε) h s
    ((c.mono sdiff_subset).union (s.preimage σ.injective)) (by venn d) (cR.union v) (le_baseConstantPart a) p (On.mono oA (by venn)) n oN
    (On.inr (on_perm.1 (by simpa))) (by rw [same, dist_comm]; exact near.trans_le' (le_add_of_nonneg_right (by positivity))) lo hi
  have dV : Disjoint (R ∪ V) (T \ S ∪ σ ⁻¹' S ∪ Q) := by venn d l dQ
  refine ⟨_, G, P, g, rG, dV.mono_left subset_union_left, hall, fun a => ⟨On.compl (oJ a) (dV.mono_left subset_union_right).symm,
    _, mem (Y := perm σ⁻¹ (J a)) (On.mono (S := σ ⁻¹' V) (on_perm.1 (by simpa using oJ a)) fun x => ?_), ?_⟩⟩
  · have a := fix x; have b := fun h => σ.injective (fix (σ x) h)
    venn a b d dQ
  · rw [same, dist_comm]
    exact near.trans_le' (le_add_of_nonneg_of_le dist_nonneg (Finset.single_le_sum (f := fun a => dist (φ (perm σ⁻¹ (J a))) (J a)) (by simp) (by simp)))

theorem exists_hall_matrix (κ : Type) [Finite κ] (h : k.Rich) (cR : R.Countable) (lo : 0 ≤ r) (hi : r ≤ Nat.card κ) (e : 0 < ε) :
    ∃ G : L.Sub κ, k G ∧ On Rᶜ G ∧ rk G = r ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {J : L.Sub (ι × κ)}, Indep X G → Indep J G → ∃ X' ≤ X,
      (∀ U, On U X → On U J → On U X') ∧ (∀ F, k ≤ F → F X → F J → F X') ∧
        r * (rk X - rk X') + exc (X'.left κ) J ≤ exc (X.tens G) J + ε * rk X := by
  cases isEmpty_or_nonempty κ
  · refine ⟨⊥, k.toClass.bot, Class.bot _, rk_bot.trans (lo.antisymm (by simpa using hi)), fun {ι _ X J} _ _ =>
      ⟨X, le_rfl, fun _ x _ => x, fun _ _ x _ => x, ?_⟩⟩
    have : exc (X.left κ) J ≤ 0 := (excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp))
    linarith [exc_nonneg (X.tens ⊥) J, mul_nonneg e.le (rk_nonneg X)]
  have pos : (0 : ℝ) < Nat.card κ := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨Φ, p, kΦ, off⟩ := h.ample.exists_packing κ cR
  obtain ⟨S, l, s, oΦ⟩ := On.exists_countable off
  obtain ⟨T, G₀, ⟨c, sub, fresh⟩, g₀, o₀, r₀, bound⟩ := good (t := r / Nat.card κ) h (le_baseConstantPart kΦ) p s (by positivity) ((div_le_one pos).2 hi)
    (div_pos e pos) R cR
  let G := pack (packAlong κ Φ) ((unpack Φ G₀).left κ)
  have mem (P : Class L) (a : P Φ) (b : P G₀) : P G := P.pack (P.packAlong a) (P.left (P.unpack a b))
  have rG : rk G = r := by
    rw [← (p.along κ).rk_unpack, (p.along κ).unpack_pack, inf_eq_left.2, rk_left, p.packs.rk_unpack, r₀, mul_div_cancel₀ _ pos.ne']
    exact fun x m => mem_pow.2 fun i => mem_pow.1 (p.packs.unpack_le G₀ (mem_left.1 m i.2)) i.1
  refine ⟨G, mem _ kΦ g₀, mem _ off (On.mono o₀ fun x a b => l (fresh ⟨b, a⟩) b), rG, fun {ι _ X J} iX iJ => ?_⟩
  have main {X : L.Sub ι} {J : L.Sub (ι × κ)} (x : On Tᶜ X) (j : On Tᶜ J) : ∃ X' ≤ X, (∀ U, On U X → On U J → On U X') ∧
      (∀ F, k ≤ F → F X → F J → F X') ∧ r * (rk X - rk X') + exc (X'.left κ) J ≤ exc (X.tens G) J + ε * rk X := by
    have iX : Indep X Φ := (On.indep_compl (On.mono oΦ sub) x).symm
    have iJ : Indep J Φ := (On.indep_compl (On.mono oΦ sub) j).symm
    let K := pack (packAlong ι Φ) (X.left κ ⊓ J)
    have memK (P : Class L) (a : P Φ) (b : P X) (c : P J) : P K := P.pack (P.packAlong a) (by in_class)
    have le : K ≤ X := (pack_mono inf_le_left).trans (p.pack_left iX).le
    have b := bound ⟨x, iX, le, memK _ (On.inl oΦ) (On.inr x) (On.inr j), X.left κ ⊓ J, by in_class, rfl⟩
    refine ⟨X ⊓ crowd S (1 - r / Nat.card κ) K, inf_le_left,
      fun U a b => Class.inf _ a (On.mono (crowd_on (memK _ (On.inl oΦ) (On.inr a) (On.inr b))) (by simp)),
      fun F l a b => F.inf a (crowd_mem (memK _ (l kΦ) a b)), ?_⟩
    have iZ := (On.indep_compl oΦ (crowd_off (c := 1 - r / Nat.card κ) (K := K))).symm
    rw [surplus] at b; generalize crowd S _ K = Z at b iZ ⊢
    have e₁ : rk (K ⊓ Z) = rk ((X ⊓ Z).left κ ⊓ J) / Nat.card κ := by
      rw [← p.rk_packAlong (by indep), show (X ⊓ Z).left κ ⊓ J = X.left κ ⊓ J ⊓ Z.left κ by ext; simp [forall_and, and_right_comm],
        (p.along ι).pack_inf, p.pack_left iZ]
    have e₂ : rk ((X.left κ ⊓ J) ⊓ (unpack Φ G₀).right ι) ≤ rk (K ⊓ G₀.pow ι) := by
      rw [← (p.along ι).rk_unpack]; refine rk_mono fun v m => ?_
      choose y a b using fun i => mem_unpack.1 (mem_right.1 m.2 i)
      have n : Sum.elim v (fun i => y i ()) ∈ packAlong ι Φ := mem_packAlong.2 b
      exact mem_unpack.2 ⟨_, ⟨mem_pack.2 ⟨v, m.1, n⟩, mem_pow.2 a⟩, n⟩
    have e₃ : rk (X.tens G ⊓ J) ≤ Nat.card κ * rk ((X.left κ ⊓ J) ⊓ (unpack Φ G₀).right ι) := by
      rw [← rk_left, ← (p.along _).rk_unpack]; refine rk_mono fun v m => ?_
      obtain ⟨y, a, n⟩ := mem_unpack.1 m
      have u := ((p.along _).mem_pack_iff n).1 ((p.pack_left (Y := X.left κ ⊓ J) (by indep)).ge ⟨a.1.1, a.2⟩)
      exact mem_left.2 fun j => ⟨mem_left.1 u j, mem_right.2 fun i => mem_left.1 (((p.along κ).mem_pack_iff (x := fun q => v ((i, q.1), q.2))
        (mem_packAlong.2 fun q => mem_packAlong.1 n (i, q))).1 (mem_right.1 a.1.2 i)) j⟩
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, rk_left, rk_tens (On.indep_compl (mem _ (On.mono oΦ sub) o₀) x).symm, rG]
    rw [e₁] at b; replace b := e₂.trans b; field_simp at b
    linarith [mul_le_mul_of_nonneg_left (rk_mono (inf_le_right : X ⊓ Z ≤ Z)) (sub_nonneg.2 hi)]
  obtain ⟨V, V', v, v', d, oG, oX⟩ := iX.symm.exists_countable
  obtain ⟨W, W', -, w', d', oG', oJ⟩ := iJ.symm.exists_countable
  obtain ⟨g, fix, d⟩ := exists_copy (S := V ∩ W) (v.mono inter_subset_left) (v'.union w') c (by venn d d')
  obtain ⟨X', le, a, b, c⟩ := main (On.compl (On.image (On.inl oX) g) d) (On.compl (On.image (On.inr oJ) g) d)
  refine ⟨perm g⁻¹ X', by simpa using (perm g⁻¹).mono le, fun U x j => (on_image_perm (g := g)).1 ?_,
    fun F l x j => F.perm_mem _ (b F l (F.perm_mem g x) (F.perm_mem g j)), ?_⟩
  · rw [perm_perm_inv]; exact a _ (On.image x g) (On.image j g)
  · rw [← (perm g).excess_hom_eq, ← (perm g).excess_hom_eq (X.tens G), perm_tens, On.fixed (On.inter oG oG') fix, Lax.map_left]; simpa using c

instance : HallLemma := ⟨exists_isHall, exists_hall_matrix⟩

end Maass
