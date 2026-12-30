import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.AlternatingPaths
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.FactorExchange
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.ExactExchange

noncomputable section
namespace RankTwoForms.Integers.Minkowski
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Set
open Maass.Hall hiding Good good exists_reorder
open GaussianFoundations.Integers (constants)

variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {Φ : L.Sub (κ ⊕ Unit)} {A : L.Sub (Unit ⊕ Unit)} {G : L.Sub Unit} {S R : Set Site}

theorem isPacking_comp [Tensor L] (a : IsPacking A) (p : IsPacking Φ) : IsPacking (A.relComp Φ) := by
  have z {x y} (m : (A.relComp Φ).Rel x y) : x = 0 ↔ y = 0 := let ⟨_, u, v⟩ := rel_relComp.1 m; (p.packs.zero_iff u).trans (a.packs.zero_iff v)
  refine ⟨?_, ?_, bot_unique fun v m => ?_, bot_unique fun v m => ?_⟩
  · rw [← relPreimage_top, relPreimage_relComp, relPreimage_top, (isMap_iff.1 (isMap_of_packing a)).1, relPreimage_top]; exact p.1
  · rw [← relImage_top, relImage_relComp, relImage_top, p.2, relImage_top, a.2]
  all_goals have := z (mem_iff_rel.1 m.1); have := m.2; simp_all [funext_iff]

def spread (Φ : L.Sub (κ ⊕ Unit)) (G : L.Sub Unit) : L.Sub κ := pack (packAlong κ Φ) ((unpack Φ G).left κ)

section
variable [Tensor L] (p : IsPacking Φ)
include p

theorem rk_spread : rk (spread Φ G) = Nat.card κ * rk G := by
  rw [spread, ← (p.along κ).rk_unpack, (p.along κ).unpack_pack, inf_eq_left.2, rk_left, p.packs.rk_unpack]
  exact fun x m => mem_pow.2 fun i => mem_pow.1 (p.packs.unpack_le G (mem_left.1 m i.2)) i.1

theorem rk_inf_spread {J : L.Sub (ι × κ)} (i : Indep J Φ) : rk (J ⊓ (spread Φ G).right ι) ≤ Nat.card κ * rk (pack (packAlong ι Φ) J ⊓ G.pow ι) := by
  trans Nat.card κ * rk (J ⊓ (unpack Φ G).right ι)
  · rw [← rk_left, ← (p.along _).rk_unpack]; refine rk_mono fun v m => ?_
    obtain ⟨y, a, n⟩ := mem_unpack.1 m
    have u := ((p.along _).mem_pack_iff n).1 ((p.pack_left i).ge a.1)
    exact mem_left.2 fun j => ⟨mem_left.1 u j, mem_right.2 fun i => mem_left.1 (((p.along κ).mem_pack_iff (x := fun q => v ((i, q.1), q.2))
      (mem_packAlong.2 fun q => mem_packAlong.1 n (i, q))).1 (mem_right.1 a.2 i)) j⟩
  rw [← (p.along ι).rk_unpack]; refine mul_le_mul_of_nonneg_left (rk_mono fun v m => ?_) (by simp)
  choose y a b using fun i => mem_unpack.1 (mem_right.1 m.2 i)
  have n : Sum.elim v (fun i => y i ()) ∈ packAlong ι Φ := mem_packAlong.2 b
  exact mem_unpack.2 ⟨_, ⟨mem_pack.2 ⟨v, m.1, n⟩, mem_pow.2 a⟩, n⟩

end

variable [World L] [HasCopies L]

theorem exists_good {t δ : ℝ} (n : Neutral Φ) (p : IsPacking Φ) (s : S.Countable) (r : R.Countable) (t0 : 0 ≤ t) (t1 : t ≤ 1) (d : 0 < δ) :
    ∃ (T : Set Site) (G : L.Sub Unit), Room S R T ∧ Neutral G ∧ On T G ∧ rk G = t ∧
      ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (x : Residue L Ω) {ι : Type} [Finite ι] {X K : Ω.Sub ι}, Test S T (x Φ) X K →
        rk (K ⊓ (x G).pow ι) ≤ surplus S (1 - t) K + δ * rk X := by
  obtain ⟨Φ, rfl⟩ := (constants L).exists_incl n
  have := (GaussianFoundations.Integers.rich (le_refl (constants L))).isRich_lin
  obtain ⟨T, G, w, o, e, b⟩ := good (SubField.isPacking_of_emb _ p) s t0 t1 d R r
  exact ⟨T, _, w, (constants L).incl_mem G, SitedFieldEmbedding.on _ o, by simpa, fun x _ _ _ _ =>
    b ⟨x.const.compEmb (constants L).incl.toEmb fun _ _ => (constants L).incl_mem, by simp⟩⟩

theorem exists_general (e : Exchange L S) {N : L.Sub κ} {r ε : ℝ} (cR : R.Countable) (n : Neutral N) (oN : On S N) (eN : turn e.A (perm e.σ N) = N)
    (lo : 0 ≤ r) (hi : r ≤ rk N) (ep : 0 < ε) : ∃ Q G, Disjoint R Q ∧ rk G = r ∧ General e Q ε N G := by
  have card := rk_le_card N
  cases isEmpty_or_nonempty κ
  · refine ⟨∅, N, by simp, by simp at card; linarith, n, le_rfl, by simp, by simp, oN, On.inl oN, fun _ _ _ X _ _ _ _ =>
      ⟨X, le_rfl, fun _ x _ => x, fun _ _ x _ => x, by simpa using mul_nonneg ep.le (rk_nonneg X)⟩⟩
  have pos : (0 : ℝ) < Nat.card κ := Nat.cast_pos.2 Nat.card_pos
  have h := GaussianFoundations.Integers.rich (le_refl (constants L))
  have dS := e.disjoint; have oA := e.on_sites; obtain ⟨cS, cN⟩ := countable_union.1 e.countable
  obtain ⟨Φ, p, (nΦ : Neutral Φ), off⟩ := h.ample.exists_packing κ (cR.union e.countable)
  obtain ⟨V, l, v, oΦ⟩ := On.exists_countable off
  obtain ⟨T, G₀, ⟨c, sub, fresh⟩, n₀, o₀, r₀, bound⟩ := exists_good (t := 1 - (rk N - r) / Nat.card κ) (Neutral.relComp e.neutral nΦ)
    (isPacking_comp e.packing p) (cS.union v) (cR.union cN) (sub_nonneg.2 ((div_le_one pos).2 (by linarith)))
    (sub_le_self _ (div_nonneg (sub_nonneg.2 hi) pos.le)) (div_pos ep pos)
  have mem (P : Class L) (a : P Φ) (b : P G₀) (c : P N) : P (spread Φ G₀ ⊓ N) := P.inf (P.pack (P.packAlong a) (P.left (P.unpack a b))) c
  obtain ⟨G, g, -, le, rG⟩ := h.exists_between (t := r) Neutral.bot (mem _ nΦ n₀ n) bot_le (by rwa [rk_bot]) <| by
    have := rk_spread p (G := G₀); rw [r₀, mul_sub, mul_div_cancel₀ _ pos.ne'] at this
    linarith [rk_sup_add_inf (spread Φ G₀) N, rk_le_card (spread Φ G₀ ⊔ N)]
  obtain ⟨π, V', fix, v', d₁, d₂, oG⟩ := exists_perm_fresh c (cR.union cN) G
  replace le : perm π G ≤ spread Φ G₀ ⊓ N := by rwa [← On.fixed (mem _ (On.mono (On.inr oΦ) sub) o₀ (On.mono (On.inl oN) sub)) fix, Emb.le_iff]
  rw [← (perm π).rk_eq] at rG; apply (constants L).perm_mem π at g
  generalize perm π G = G at *
  refine ⟨T \ S ∪ V', G, by venn fresh l d₂, rG, g, le.trans inf_le_right, (c.mono sdiff_subset).union v', by venn sub fresh l d₁ d₂, oN, On.mono oG (by venn), ?_⟩
  intro Ω _ _ x ι _ X J oX oJ (eJ : e.exact x J)
  have q := x.isPacking nΦ p; replace oΦ := x.on oΦ; replace oN := x.on oN
  have iX : Indep X (x Φ) := On.indep oX oΦ (by venn sub)
  have oY : On (e.new ∪ T \ S)ᶜ (X.tens (x N) ⊓ J) :=
    Class.inf _ (Class.tens _ (On.mono oX (by venn)) (On.mono oN (by venn dS))) (On.mono oJ (by venn))
  have eY := Exchange.exact_iff.1 (Class.inf _ (Class.tens _ (e.exact_off x (On.mono oX (by venn))) (e.exact_of_turn_perm_eq x eN)) eJ)
  have iY := On.indep oY oΦ (by venn sub l)
  let K := pack (packAlong ι (x Φ)) (X.tens (x N) ⊓ J)
  have memK (P : Class Ω) (a : P (x Φ)) (b : P (x N)) (c : P X) (d : P J) : P K := P.pack (P.packAlong a) (P.inf (P.tens c b) d)
  have eA : x (e.A.relComp Φ) = (x e.A).relComp (x Φ) := x.const.map_relComp e.neutral nΦ
  have b := bound x (X := X) (K := K) ⟨On.mono oX (by venn), eA ▸ Indep.symm ((Apart X).relComp (On.indep (x.on oA) oX (by venn)) iX.symm),
    (pack_mono (inf_le_left.trans inf_le_left)).trans (q.pack_left iX).le,
    memK _ (On.inl (On.inr oΦ)) (On.inl (On.inl oN)) (On.mono oX (by venn)) (On.mono oJ (by venn)),
    perm e.σ (X.tens (x N) ⊓ J), on_perm.2 (On.mono oY fun s => by 
      have a := e.fix s; have b := e.maps s; rw [mem_preimage]; generalize e.σ s = u at a b; by_cases m : s ∈ S <;> venn a b m dS fresh l), by
      obtain ⟨φ, same⟩ := exists_emb (x.isPacking e.neutral e.packing)
      have := (same _).symm.trans ((x.isPacking e.neutral e.packing).pack_left (On.indep oΦ (x.on oA) (by venn l)))
      rw [eA, pack_relComp, same, Hom.map_pack, Hom.map_packAlong, this, ← same, eY]⟩
  refine ⟨X ⊓ crowd (S ∪ V) ((rk N - r) / Nat.card κ) K, inf_le_left, fun U a b => Class.inf _ a (On.mono (crowd_on
    (memK _ (On.inl oΦ) (On.inr (On.inl oN)) (On.inr (On.inr a)) (On.inr b))) (by venn)), fun F k a b => F.inf a (crowd_mem (memK _ (k nΦ) (k n) a b)), ?_⟩
  have oZ := crowd_off (S := S ∪ V) (c := (rk N - r) / Nat.card κ) (K := K)
  rw [sub_sub_cancel, surplus] at b; generalize crowd _ _ K = Z at b oZ ⊢
  have iZ := On.indep oZ oΦ (by venn)
  have e₁ : rk (K ⊓ Z) = rk ((X ⊓ Z).tens (x N) ⊓ J) / Nat.card κ := by
    rw [show (X ⊓ Z).tens (x N) ⊓ J = X.tens (x N) ⊓ J ⊓ Z.left κ by simp only [tens, left_inf]; ac_rfl,
      ← q.rk_packAlong ((Apart (x Φ)).inf iY ((Apart (x Φ)).left iZ)), (q.along ι).pack_inf, q.pack_left iZ]
  have e₂ : rk (X.tens (x G) ⊓ J) ≤ Nat.card κ * rk (K ⊓ (x G₀).pow ι) := by
    have : x.const (spread Φ G₀) = spread (x.const Φ) (x.const G₀) := by
      have a : constants L Φ := nΦ; have b : constants L G₀ := n₀
      simp (disch := (intros; in_class)) only [spread, pack, unpack, packAlong, PHom.map_map, PHom.map_inf, PHom.map_comap, PHom.map_inter, PHom.map_left]
    exact (rk_inf_spread q iY).trans' (rk_mono (le_inf (inf_le_inf_right _ (tens_mono le_rfl (x.mono (le.trans inf_le_right))))
      fun _ m => mem_right.2 fun i => this.le (x.mono (le.trans inf_le_left) (mem_right.1 m.1.2 i))))
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, rk_tens (On.indep oX (x.on oG) (by venn)), x.rk_eq, rG,
    rk_tens ((Apart (x N)).inf (On.indep oX oN (by venn)) (On.indep oZ oN (by venn))), x.rk_eq]
  rw [e₁] at b; field_simp at b
  linarith [mul_le_mul_of_nonneg_left (rk_mono (inf_le_right : X ⊓ Z ≤ Z)) (sub_nonneg.2 hi)]

instance : HasGeneral L where
  exists_general e _ _ _ _ _ := exists_general e
  exists_exchange {S R _ _ _ _} J s r := by
    obtain ⟨σ, d, fix⟩ := exists_exchange s r
    obtain ⟨A, n, off, p, e⟩ := exists_swap (R := R \ S) (fun a => perm σ⁻¹ (J a)) σ (r.mono sdiff_subset) fun x _ => fix x (by grind)
    obtain ⟨T, l, c, o⟩ := On.exists_countable off
    exact ⟨⟨σ⁻¹, A, T \ S ∪ σ ⁻¹' S, s.union ((c.mono sdiff_subset).union (s.preimage σ.injective)), by venn d, n, p, On.mono o (by venn),
      fun x _ => Equiv.Perm.inv_eq_iff_eq.2 (fix x (by grind)).symm, fun x m => .inr (by simpa)⟩, by venn d l, by simpa using e⟩

end RankTwoForms.Integers.Minkowski
