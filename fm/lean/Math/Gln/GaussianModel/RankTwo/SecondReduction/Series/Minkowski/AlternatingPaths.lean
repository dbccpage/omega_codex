import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.HallBlock

noncomputable section
namespace RankTwoForms.Integers.Minkowski
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Lin.Sub Set
open Maass.Hall hiding Good good exists_reorder
variable {L : Lin} [Tensor L] {μ : Type} [Finite μ] {S R T : Set Site} {G : L.Sub Unit} {A : L.Sub (μ ⊕ Unit)} {t δ η : ℝ}

def Good (S : Set Site) (A : L.Sub (μ ⊕ Unit)) (t δ : ℝ) : Prop :=
  ∀ R : Set Site, R.Countable → ∃ (T : Set Site) (G : L.Sub Unit), Room S R T ∧ On T G ∧ rk G = t ∧
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding L Ω) {ι : Type} [Finite ι] {X K : Ω.Sub ι}, Test S T (j A) X K →
      rk (K ⊓ (j G).pow ι) ≤ surplus S (1 - t) K + δ * rk X

theorem Good.mono (h : Good S A t δ) (l : δ ≤ η) : Good S A t η := fun R r =>
  let ⟨T, G, w, o, e, b⟩ := h R r; ⟨T, G, w, o, e, fun j _ _ _ _ x => (b j x).trans (by gcongr; simp)⟩

variable [IsRich L] (p : IsPacking A)
include p

theorem exists_reorder (r : R.Countable) (w : Room S R T) (o : On T G) (e : 0 < η) :
    ∃ (T' : Set Site) (Θ : L.Sub (Unit ⊕ Unit)) (σ : Equiv.Perm Site), T ⊆ T' ∧ Room S R T' ∧ On T' Θ ∧ IsPacking Θ ∧ (∀ s ∉ T', σ s = s) ∧
      T ∪ T'ᶜ ⊆ σ ⁻¹' Sᶜ ∧ ∀ {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding L Ω) {ι : Type} [Finite ι] {X K Z : Ω.Sub ι}, Test S T' (j A) X K → Z ≤ X → On T'ᶜ Z →
        exc (perm σ ((j G).pow ι ⊓ (K ⊔ Z))) (turn (j Θ) ((j G).pow ι ⊓ (K ⊔ Z))) ≤ η * rk X := by
  obtain ⟨c, sub, fresh⟩ := w
  obtain ⟨σ, d, f⟩ := exists_exchange (c.mono sub) (r.union c)
  obtain ⟨Θ, -, off, q, near⟩ := rich_top.swaps σ (R \ S) (r.mono sdiff_subset) (fun s _ => f s (by grind)) (X := A.prod G) trivial η e
  obtain ⟨V, l, v, oΘ⟩ := On.exists_countable off
  obtain ⟨T', e'⟩ : ∃ T', T' = T ∪ σ ⁻¹' S ∪ V := ⟨_, rfl⟩
  replace f : ∀ s ∉ T', σ s = s := fun s _ => f s (by grind)
  replace oΘ : On T' Θ := On.mono oΘ (by grind)
  replace o : On T' G := On.mono o (by grind)
  refine ⟨T', Θ, σ, by grind, ⟨e' ▸ (c.union ((c.mono sub).preimage σ.injective)).union v, by grind, by grind⟩, oΘ, q, f, by grind, ?_⟩
  intro Ω _ j ι _ X K Z x z oZ
  replace p := p.hom j.toHom; replace q := q.hom j.toHom; replace oΘ := j.on oΘ; replace o := j.on o
  rw [← j.dist_eq, map_turn, j.map_perm, Lax.map_prod] at near
  generalize j A = A, j G = G, j Θ = Θ at *
  obtain ⟨φ, same⟩ := exists_emb q
  have still {κ : Type} [Finite κ] {Y : Ω.Sub κ} (y : On T'ᶜ Y) : φ Y = Y ∧ perm σ Y = Y :=
    ⟨same Y ▸ q.pack_left (On.indep_compl oΘ y).symm, On.fixed y f⟩
  have ind {κ : Type} [Finite κ] {Y : Ω.Sub κ} (y : Indep X Y) : Indep X (perm σ Y) ∧ Indep X (φ Y) :=
    ⟨(still x.off).2 ▸ y.perm σ, same Y ▸ Indep.symm ((Apart X).pack ((Apart X).packAlong (On.indep_compl oΘ x.off)) ((Apart X).left y.symm))⟩
  obtain ⟨Y, y, eK⟩ := x.eq
  have e₁ : perm σ K = pack (packAlong ι (perm σ A)) Y := by simp [← eK, still y]
  have e₂ : φ K = pack (packAlong ι (φ A)) Y := by simp [← eK, still y]
  have b := excess_pack_packAlong_le (Y := Y) (p.perm σ) (ind x.apart).1 (ind x.apart).2 (by rw [← e₁, ← (still x.off).2]; simpa using x.le)
  have iG := ind (On.indep_compl o x.off).symm
  rw [← e₁, ← e₂] at b
  rw [same, dist_comm, Lax.map_prod, Lax.map_prod, dist_prod] at near
  rw [same, ← inf_eq_right.2 (sup_le x.le z), ← inf_assoc, inf_comm _ X]
  simp only [Hom.map_inf, Hom.map_sup, Lax.map_pow, still x.off, still oZ]
  grw [excess_inf_inf, excess_sup_right_le, b, exc_inf_pow_eq_rk_mul iG.1 iG.2]
  nlinarith [rk_nonneg X, excess_le_dist₂ (perm σ A) (φ A), excess_le_dist₂ (perm σ G) (φ G)]

variable [Complete L]

theorem Good.paths (good : Good S A t δ) (d : 0 ≤ δ) (r : R.Countable) (n : ℕ) (e : 0 < η) :
    ∃ (T : Set Site) (κ : Type) (_ : Finite κ) (H : L.Sub κ) (Λ : L.Sub (κ ⊕ Unit)) (U : L.Sub Unit), Room S R T ∧ Nat.card κ = n ∧ IsMap Λ ∧
      (On T Λ ∧ On T H ∧ On T U) ∧ On Sᶜ U ∧ rk H = n * t ∧ rk U = t ^ n ∧
      ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding L Ω) {ι : Type} [Finite ι] {X K : Ω.Sub ι}, Test S T (j A) X K →
        ∃ Z ≤ X, ∃ y ≥ 0, Z ≤ (j U).pow ι ∧ On Sᶜ Z ∧ (∀ V, T ⊆ V → On V K → On V Z) ∧ exc Z (pack (packAlong ι (j Λ)) (K.tens (j H))) ≤ η * rk X ∧
          rk (K.tens (j H)) ≤ n * (surplus S (1 - t) K + δ * rk X) - y + η * rk X ∧ n * t ^ n * (δ * rk X) - y ≤ rk Z := by
  induction n generalizing η with
  | zero =>
    obtain ⟨T, -, w, -⟩ := good R r
    refine ⟨T, Empty, inferInstance, ⊤, ker .snd, ⊤, w, by simp, ⟨0, by simp [funext_iff, Unique.forall_iff]⟩,
      ⟨by in_class, by in_class, by in_class⟩, by in_class, by simp, by simp, fun _ ι _ X K _ => ?_⟩
    have := mul_nonneg e.le (rk_nonneg X)
    exact ⟨⊥, bot_le, 0, le_rfl, bot_le, by in_class, fun _ _ _ => by in_class, (excess_eq_zero₂.2 bot_le).trans_le this, (rk_le_card _).trans (by simpa), by simp⟩
  | succ n ih =>
    obtain ⟨T, κ, _, H, Λ, U, ⟨c, sub, fresh⟩, card, map, ⟨oΛ, oH, oU⟩, offU, rH, rU, old⟩ := ih (half_pos e)
    clear ih
    obtain ⟨T₁, G, w, oG, rG, bound⟩ := good _ (r.union c)
    obtain ⟨T', Θ, σ, l, ⟨c', sub', fresh'⟩, oΘ, q, fix, move, near⟩ := exists_reorder p (r.union c) w oG (half_pos e)
    obtain ⟨map₁, rH', -⟩ := grow_spec map H G
    have sub₁ := w.sub
    have oU' : On T'ᶜ U := On.mono (On.inter oU offU) (by venn fresh')
    have oG' := On.mono oG l
    have o₁ : On (T ∪ T') (shift Λ) := Class.comap _ (On.inl oΛ)
    refine ⟨T ∪ T', Option κ, inferInstance, grow Λ H G, Θ.relComp (shift Λ), perm σ (G ⊓ U), ⟨c.union c', sub.trans subset_union_left, by venn fresh fresh'⟩,
      by simp [card], isMap_comp (isMap_of_packing q) map₁, ⟨Class.relComp _ (On.inr oΘ) o₁, Class.inf _ (Class.comap _ (On.inl oH)) (Class.unpack _ o₁ (On.inr oG')),
        on_perm_of_fix fix subset_union_right (Class.inf _ (On.inr oG') (On.inl oU))⟩,
      on_perm.2 (On.mono (Class.inf _ (On.inl oG) (On.inr oU')) move), by rw [rH', rH, rG]; push_cast; ring,
      by rw [Emb.rk_eq, (On.indep_compl oG' oU').rk_inf, rG, rU, pow_succ'], fun j ι _ X K x => ?_⟩
    have x' := x.mono subset_union_right
    obtain ⟨Z, zX, y, y0, zU, offZ, oZ, err, ker, big⟩ := old j (x.mono subset_union_left)
    have oZ' : On T'ᶜ Z := On.mono (On.inter offZ (oZ _ subset_union_left (On.mono x'.on_sites (union_subset_union_left _ sub))))
      (by venn fresh')
    have b := bound j (x'.mono l)
    obtain ⟨b₁, b₂⟩ := (grow_spec (isMap_hom map j.toHom) (j H) (j G)).2.2 K
    have iK : Indep K (j U) := On.indep_compl x.on_sites (j.on (On.mono (On.inter oU offU) (by venn)))
    have s := le_mul_surplus j.rich_range (c.mono sub) (by simp) (j.on offU) iK offZ zU (1 - t)
    replace near := near j x' zX oZ'
    obtain ⟨φ, same⟩ := exists_emb (q.hom j.toHom)
    rw [← j.on_iff] at oG oG' oU oU'; rw [← j.rk_eq] at rG rU
    rw [map_grow, Hom.map_relComp, map_shift, pack_relComp, j.map_perm, Hom.map_inf _ G]
    generalize pack (packAlong ι (j Λ)) (K.tens (j H)) = O, j G = G, j U = U at *
    refine ⟨perm σ (G.pow ι ⊓ (K ⊓ U.pow ι ⊔ Z)), ?_, y + (surplus S (1 - t) K + δ * rk X - rk (K ⊓ G.pow ι)) + exc Z (K ⊔ G.pow ι),
      by linarith [exc_nonneg Z (K ⊔ G.pow ι)], ?_, on_perm.2 (On.mono ?_ move), fun V v oK => ?_, ?_, ?_, ?_⟩
    · rw [← On.fixed x'.off fix, Emb.le_iff]; exact inf_le_right.trans (sup_le (inf_le_left.trans x.le) zX)
    · rw [← Lax.map_pow, Emb.le_iff]
      exact fun v m => mem_pow.2 fun i => ⟨mem_pow.1 m.1 i, mem_pow.1 (sup_le (inf_le_right (a := K)) zU m.2) i⟩
    · exact Class.inf _ (Class.pow _ (On.inl oG))
        (Class.sup _ (Class.inf _ (On.mono x'.on_sites (union_subset_union_left _ sub₁)) (Class.pow _ (On.inr oU'))) (On.inr oZ'))
    · rw [union_subset_iff] at v
      exact on_perm_of_fix fix v.2 (Class.inf _ (Class.pow _ (On.mono oG' v.2))
        (Class.sup _ (Class.inf _ oK (Class.pow _ (On.mono oU v.1))) (oZ V v.1 oK)))
    · have : exc (turn (j Θ) (G.pow ι ⊓ (K ⊔ Z))) (turn (j Θ) (pack (packAlong ι (shift (j Λ))) (K.tens (grow (j Λ) (j H) G)))) ≤ exc Z O := by
        grw [same, same, Emb.excess_hom_eq, ← b₂, excess_inf_inf, excess_sup_sup]; simp
      grw [inf_le_left (a := K), excess_triangle₄ _ (turn (j Θ) (G.pow ι ⊓ (K ⊔ Z))), this, near]; linarith
    · push_cast; linarith [excess_triangle₄ Z O (K ⊔ G.pow ι)]
    · have t0 : 0 ≤ t := rG ▸ rk_nonneg G
      have t1 : 0 ≤ 1 - t := sub_nonneg.2 (rG ▸ rk_le_one G)
      rw [Emb.rk_eq, rk_step iK (On.indep_compl oG' oU') zU, excess_eq_rank_sub_rank_inf₂ Z K, inf_comm Z, pow_succ]; rw [rU] at s ⊢; push_cast
      linarith [mul_le_mul_of_nonneg_left big t0, mul_nonneg t1 y0, mul_le_of_le_one_left (sub_nonneg.2 b) (rU ▸ rk_le_one U),
        mul_nonneg (mul_nonneg t1 (pow_nonneg t0 n)) (mul_nonneg d (rk_nonneg X))]

theorem Good.improve (good : Good S A t δ) (t0 : 0 < t) {n : ℕ} (big : 3 ≤ n * δ) : Good S A t (δ - t ^ n / n) := fun R r => by
  have d : 0 < δ := pos_of_mul_pos_right (by linarith) n.cast_nonneg
  have n0 : (0 : ℝ) < n := pos_of_mul_pos_left (by linarith) d.le
  obtain ⟨T, κ, _, H, Λ, U, ⟨c, sub, fresh⟩, card, -, ⟨-, oH, oU⟩, -, rH, rU, b⟩ := good.paths p d.le r n (pow_pos t0 n)
  have : Nonempty κ := (Nat.card_pos_iff.1 (card ▸ Nat.cast_pos.1 n0)).1
  obtain ⟨Φ, q, -, off⟩ := (rich_top (Ω := L)).ample.exists_packing κ (r.union c)
  obtain ⟨V, l, v, oΦ⟩ := On.exists_countable off
  refine ⟨T ∪ V, pack Φ H, ⟨c.union v, sub.trans subset_union_left, by venn fresh l⟩, Class.pack _ (On.inr oΦ) (On.inl oH),
    by rw [q.rk_pack (On.indep_compl (On.inr oH) off), card, rH]; field_simp, fun j ι _ X K x => ?_⟩
  obtain ⟨Z, zX, y, -, zU, -, -, -, ker, lo⟩ := b j (x.mono subset_union_left)
  have iH := On.indep_compl (j.on (On.inr oH)) (j.on off)
  have iK := On.indep x.on_sites (j.on oΦ) (by venn sub l)
  have hi := rk_mono (le_inf zX zU)
  replace q := q.hom j.toHom
  rw [rk_inf_pow (On.indep_compl (j.on (On.inl oU)) x.off).symm, j.rk_eq, rU] at hi
  rw [Hom.map_pack, ← q.pack_tens iK, q.rk_packAlong (by indep), card]; field_simp
  linarith [mul_le_mul_of_nonneg_left big (mul_nonneg (pow_pos t0 n).le (rk_nonneg X))]

theorem good (s : S.Countable) (t0 : 0 ≤ t) (t1 : t ≤ 1) (d : 0 < δ) : Good S A t δ := by
  have start : Good S A t t := fun R r => by
    obtain ⟨G, -, off, e⟩ := (rich_top (Ω := L)).ample.exists_rk (s.union r) t0 t1
    obtain ⟨V, l, v, o⟩ := On.exists_countable off
    refine ⟨S ∪ V, G, ⟨s.union v, by simp, by venn l⟩, On.inr o, e, fun j ι _ X K x => ?_⟩
    have : 0 ≤ surplus S (1 - t) K := by simpa [rk_bot] using le_surplus (S := S) (Class.bot _) (1 - t) K
    linarith [rk_mono (inf_le_inf_right ((j G).pow ι) x.le), (j.rk_eq G).trans e ▸ rk_inf_pow (On.indep_compl (j.on (On.inr o)) x.off).symm]
  obtain rfl | t0 := t0.eq_or_lt
  · exact start.mono d.le
  obtain ⟨n, big⟩ := exists_nat_ge (3 / δ)
  have pos : 0 < t ^ n / n := div_pos (pow_pos t0 n) (big.trans_lt' (by positivity))
  have all (m : ℕ) : ∀ η ≥ δ, t ≤ η + m * (t ^ n / n) → Good S A t η := by
    induction m with
    | zero => exact fun η _ l => start.mono (by simpa using l)
    | succ m ih =>
      intro η l u; push_cast at u
      simpa using (ih (η + t ^ n / n) (by linarith) (by linarith)).improve p t0 (n := n) (((div_le_iff₀ d).1 big).trans (by gcongr; linarith))
  obtain ⟨m, l⟩ := exists_nat_ge (t / (t ^ n / n))
  exact all m δ le_rfl (by linarith [(div_le_iff₀ pos).1 l])

end RankTwoForms.Integers.Minkowski
