import Gln.GaussianModel.MaassForms.RichFields.Hall.BidiagonalBlock

noncomputable section
namespace Maass.Hall
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Set
variable {L : Lin} [Tensor L] {ι μ : Type} [Finite ι] [Finite μ] {S R T T' V : Set Site} {G : L.Sub Unit} {X K : L.Sub ι}
  {A : L.Sub (μ ⊕ Unit)} {k : SubField L} {t δ η : ℝ}

scoped macro "venn" hs:(ppSpace colGt ident)* : tactic => `(tactic| (
  clear * - $hs*
  simp only [Set.subset_def, Set.disjoint_left, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_preimage] at *
  grind (ematch := 20)))

structure Test (S T : Set Site) (A : L.Sub (μ ⊕ Unit)) (X K : L.Sub ι) : Prop where
  off : On Tᶜ X
  apart : Indep X A
  le : K ≤ X
  on_sites : On (S ∪ Tᶜ) K
  eq : ∃ Y, On Tᶜ Y ∧ pack (packAlong ι A) Y = K

theorem Test.mono (h : Test S T' A X K) (l : T ⊆ T') : Test S T A X K :=
  ⟨On.mono h.off (by simpa), h.apart, h.le, On.mono h.on_sites (by grind), h.eq.imp fun _ m => ⟨On.mono m.1 (by simpa), m.2⟩⟩

structure Room (S R T : Set Site) : Prop where
  countable : T.Countable
  sub : S ⊆ T
  fresh : R ∩ T ⊆ S

theorem on_perm_of_fix {σ : Equiv.Perm Site} (f : ∀ s ∉ T, σ s = s) (l : T ⊆ V) (o : On V K) : On V (perm σ K) :=
  on_perm.2 <| On.mono o fun s m => by_contra fun n => n <| show σ s ∈ V by rwa [σ.injective (f (σ s) fun h => n (l h))]

theorem exists_reorder (h : k.Rich) (a : old k A) (p : IsPacking A) (r : R.Countable) (w : Room S R T) (g : k G) (o : On T G) (e : 0 < η) :
    ∃ (T' : Set Site) (Θ : L.Sub (Unit ⊕ Unit)) (σ : Equiv.Perm Site), T ⊆ T' ∧ Room S R T' ∧ k Θ ∧ On T' Θ ∧ IsPacking Θ ∧ (∀ s ∉ T', σ s = s) ∧
      T ∪ T'ᶜ ⊆ σ ⁻¹' Sᶜ ∧ ∀ {ι : Type} [Finite ι] {X K Z : L.Sub ι}, Test S T' A X K → Z ≤ X → On T'ᶜ Z →
        exc (perm σ (G.pow ι ⊓ (K ⊔ Z))) (turn Θ (G.pow ι ⊓ (K ⊔ Z))) ≤ η * rk X := by
  obtain ⟨c, sub, fresh⟩ := w
  obtain ⟨σ, d, f⟩ := exists_exchange (c.mono sub) (r.union c)
  obtain ⟨Θ, m, off, q, near⟩ := swaps_baseConstants h.swaps σ (R \ S) (r.mono sdiff_subset) (fun s _ => f s (by grind)) (Class.prod _ a (le_baseConstantPart g)) η e
  obtain ⟨V, l, v, oΘ⟩ := On.exists_countable off
  obtain ⟨T', e'⟩ : ∃ T', T' = T ∪ σ ⁻¹' S ∪ V := ⟨_, rfl⟩
  replace f : ∀ s ∉ T', σ s = s := fun s _ => f s (by grind)
  replace oΘ : On T' Θ := On.mono oΘ (by grind)
  replace o : On T' G := On.mono o (by grind)
  refine ⟨T', Θ, σ, by grind, ⟨e' ▸ (c.union ((c.mono sub).preimage σ.injective)).union v, by grind, by grind⟩, m, oΘ, q, f, by grind, ?_⟩
  intro ι _ X K Z x z oZ
  obtain ⟨φ, same⟩ := exists_emb q
  have still {κ : Type} [Finite κ] {Y : L.Sub κ} (y : On T'ᶜ Y) : φ Y = Y ∧ perm σ Y = Y :=
    ⟨same Y ▸ q.pack_left (On.indep_compl oΘ y).symm, On.fixed y f⟩
  have ind {κ : Type} [Finite κ] {Y : L.Sub κ} (y : Indep X Y) : Indep X (perm σ Y) ∧ Indep X (φ Y) :=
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

def Good (k : SubField L) (S : Set Site) (A : L.Sub (μ ⊕ Unit)) (t δ : ℝ) : Prop :=
  ∀ R : Set Site, R.Countable → ∃ (T : Set Site) (G : L.Sub Unit), Room S R T ∧ k G ∧ On T G ∧ rk G = t ∧
    ∀ {ι : Type} [Finite ι] {X K : L.Sub ι}, Test S T A X K → rk (K ⊓ G.pow ι) ≤ surplus S (1 - t) K + δ * rk X

theorem Good.mono (h : Good k S A t δ) (l : δ ≤ η) : Good k S A t η := fun R r =>
  let ⟨T, G, w, g, o, e, b⟩ := h R r; ⟨T, G, w, g, o, e, fun x => (b x).trans (by gcongr; simp)⟩

variable [Complete L] (h : k.Rich) (a : old k A) (p : IsPacking A)
include h a p

theorem Good.paths (good : Good k S A t δ) (d : 0 ≤ δ) (r : R.Countable) (n : ℕ) (e : 0 < η) :
    ∃ (T : Set Site) (κ : Type) (_ : Finite κ) (H : L.Sub κ) (Λ : L.Sub (κ ⊕ Unit)) (U : L.Sub Unit), Room S R T ∧ Nat.card κ = n ∧ IsMap Λ ∧
      (k Λ ∧ k H ∧ k U) ∧ (On T Λ ∧ On T H ∧ On T U) ∧ On Sᶜ U ∧ rk H = n * t ∧ rk U = t ^ n ∧
      ∀ {ι : Type} [Finite ι] {X K : L.Sub ι}, Test S T A X K → ∃ Z ≤ X, ∃ y ≥ 0, Z ≤ U.pow ι ∧ On Sᶜ Z ∧ (∀ V, T ⊆ V → On V K → On V Z) ∧
        exc Z (pack (packAlong ι Λ) (K.tens H)) ≤ η * rk X ∧ rk (K.tens H) ≤ n * (surplus S (1 - t) K + δ * rk X) - y + η * rk X ∧
        n * t ^ n * (δ * rk X) - y ≤ rk Z := by
  induction n generalizing η with
  | zero =>
    obtain ⟨T, -, w, -⟩ := good R r
    refine ⟨T, Empty, inferInstance, ⊤, ker .snd, ⊤, w, by simp, ⟨0, by simp [funext_iff, Unique.forall_iff]⟩, ⟨by in_class, k.top, k.top⟩,
      ⟨by in_class, by in_class, by in_class⟩, by in_class, by simp, by simp, fun {ι _ X K} _ => ?_⟩
    have := mul_nonneg e.le (rk_nonneg X)
    exact ⟨⊥, bot_le, 0, le_rfl, bot_le, by in_class, fun _ _ _ => by in_class, (excess_eq_zero₂.2 bot_le).trans_le this, (rk_le_card _).trans (by simpa), by simp⟩
  | succ n ih =>
    obtain ⟨T, κ, _, H, Λ, U, ⟨c, sub, fresh⟩, card, map, ⟨kΛ, kH, kU⟩, ⟨oΛ, oH, oU⟩, offU, rH, rU, old⟩ := ih (half_pos e)
    clear ih
    obtain ⟨T₁, G, w, kG, oG, rG, bound⟩ := good _ (r.union c)
    obtain ⟨T', Θ, σ, l, ⟨c', sub', fresh'⟩, kΘ, oΘ, q, fix, move, near⟩ := exists_reorder h a p (r.union c) w kG oG (half_pos e)
    obtain ⟨Λ₁, H', map₁, mem₁, rH', block⟩ := map.block H G
    obtain ⟨Λ', map', mem', out⟩ := map₁.comp (isMap_of_packing q)
    have sub₁ := w.sub
    have oU' : On T'ᶜ U := On.mono (On.inter oU offU) (by venn fresh')
    have iG : Indep G U := On.indep_compl (On.mono oG l) oU'
    have k₁ := mem₁ k.toClass kΛ kH kG
    have o₁ := mem₁ (On (T ∪ T')) (On.inl oΛ) (On.inl oH) (On.inr (On.mono oG l))
    refine ⟨T ∪ T', Option κ, inferInstance, H', Λ', perm σ (G ⊓ U), ⟨c.union c', sub.trans subset_union_left, by venn fresh fresh'⟩,
      by simp [card], map', ⟨mem' _ k₁.1 kΘ, k₁.2, k.perm_mem σ (k.inf kG kU)⟩,
      ⟨mem' _ o₁.1 (On.inr oΘ), o₁.2, on_perm_of_fix fix subset_union_right (Class.inf _ (On.inr (On.mono oG l)) (On.inl oU))⟩,
      on_perm.2 (On.mono (Class.inf _ (On.inl oG) (On.inr oU')) move), by rw [rH', rH, rG]; push_cast; ring,
      by rw [Emb.rk_eq, iG.rk_inf, rG, rU, pow_succ'], fun {ι _ X K} x => ?_⟩
    have x' := x.mono subset_union_right
    obtain ⟨Z, zX, y, y0, zU, offZ, oZ, err, ker, big⟩ := old (x.mono subset_union_left)
    have oZ' : On T'ᶜ Z := On.mono (On.inter offZ (oZ _ subset_union_left (On.mono x'.on_sites (union_subset_union_left _ sub))))
      (by venn fresh')
    have iK : Indep K U := On.indep_compl x.on_sites (On.mono (On.inter oU offU) (by venn))
    have b := bound (x'.mono l)
    obtain ⟨b₁, b₂⟩ := block K
    generalize pack (packAlong ι Λ) (K.tens H) = O at *
    refine ⟨perm σ (G.pow ι ⊓ (K ⊓ U.pow ι ⊔ Z)), ?_, y + (surplus S (1 - t) K + δ * rk X - rk (K ⊓ G.pow ι)) + exc Z (K ⊔ G.pow ι),
      by linarith [exc_nonneg Z (K ⊔ G.pow ι)], ?_, on_perm.2 (On.mono ?_ move), fun V v oK => ?_, ?_, ?_, ?_⟩
    · rw [← On.fixed x'.off fix, Emb.le_iff]; exact inf_le_right.trans (sup_le (inf_le_left.trans x.le) zX)
    · rw [← Lax.map_pow, Emb.le_iff]
      exact fun v m => mem_pow.2 fun i => ⟨mem_pow.1 m.1 i, mem_pow.1 (sup_le (inf_le_right (a := K)) zU m.2) i⟩
    · exact Class.inf _ (Class.pow _ (On.inl oG))
        (Class.sup _ (Class.inf _ (On.mono x'.on_sites (union_subset_union_left _ sub₁)) (Class.pow _ (On.inr oU'))) (On.inr oZ'))
    · rw [union_subset_iff] at v
      exact on_perm_of_fix fix v.2 (Class.inf _ (Class.pow _ (On.mono oG (l.trans v.2)))
        (Class.sup _ (Class.inf _ oK (Class.pow _ (On.mono oU v.1))) (oZ V v.1 oK)))
    · obtain ⟨φ, same⟩ := exists_emb q
      have : exc (turn Θ (G.pow ι ⊓ (K ⊔ Z))) (turn Θ (pack (packAlong ι Λ₁) (K.tens H'))) ≤ exc Z O := by
        grw [same, same, Emb.excess_hom_eq, ← b₂, excess_inf_inf, excess_sup_sup]; simp
      grw [← out, inf_le_left (a := K), excess_triangle₄ _ (turn Θ (G.pow ι ⊓ (K ⊔ Z))), this, near x' zX oZ']; linarith
    · push_cast; linarith [excess_triangle₄ Z O (K ⊔ G.pow ι)]
    · have t0 : 0 ≤ t := rG ▸ rk_nonneg G
      have t1 : 0 ≤ 1 - t := sub_nonneg.2 (rG ▸ rk_le_one G)
      have s := le_mul_surplus h (c.mono sub) kU offU iK offZ zU (1 - t)
      rw [Emb.rk_eq, rk_step iK iG zU, excess_eq_rank_sub_rank_inf₂ Z K, inf_comm Z, pow_succ]; rw [rU] at s ⊢; push_cast
      linarith [mul_le_mul_of_nonneg_left big t0, mul_nonneg t1 y0, mul_le_of_le_one_left (sub_nonneg.2 b) (rU ▸ rk_le_one U),
        mul_nonneg (mul_nonneg t1 (pow_nonneg t0 n)) (mul_nonneg d (rk_nonneg X))]

theorem Good.improve (good : Good k S A t δ) (t0 : 0 < t) {n : ℕ} (big : 3 ≤ n * δ) : Good k S A t (δ - t ^ n / n) := fun R r => by
  have d : 0 < δ := pos_of_mul_pos_right (by linarith) n.cast_nonneg
  have n0 : (0 : ℝ) < n := pos_of_mul_pos_left (by linarith) d.le
  obtain ⟨T, κ, _, H, Λ, U, ⟨c, sub, fresh⟩, card, -, ⟨-, kH, -⟩, ⟨-, oH, oU⟩, -, rH, rU, b⟩ := good.paths h a p d.le r n (pow_pos t0 n)
  have : Nonempty κ := (Nat.card_pos_iff.1 (card ▸ Nat.cast_pos.1 n0)).1
  obtain ⟨Φ, q, kΦ, off⟩ := h.ample.exists_packing κ (r.union c)
  obtain ⟨V, l, v, oΦ⟩ := On.exists_countable off
  have iH : Indep H Φ := On.indep_compl (On.inr oH) off
  refine ⟨T ∪ V, pack Φ H, ⟨c.union v, sub.trans subset_union_left, by venn fresh l⟩, k.toClass.pack kΦ kH, Class.pack _ (On.inr oΦ) (On.inl oH),
    by rw [q.rk_pack iH, card, rH]; field_simp, fun {ι _ X K} x => ?_⟩
  obtain ⟨Z, zX, y, -, zU, -, -, -, ker, lo⟩ := b (x.mono subset_union_left)
  have iK : Indep K Φ := On.indep x.on_sites oΦ (by venn sub l)
  have hi := rk_mono (le_inf zX zU)
  rw [rk_inf_pow (On.indep_compl (On.inl oU) x.off).symm, rU] at hi
  rw [← q.pack_tens iK, q.rk_packAlong (by indep), card]; field_simp
  linarith [mul_le_mul_of_nonneg_left big (mul_nonneg (pow_pos t0 n).le (rk_nonneg X))]

theorem good (s : S.Countable) (t0 : 0 ≤ t) (t1 : t ≤ 1) (d : 0 < δ) : Good k S A t δ := by
  have start : Good k S A t t := fun R r => by
    obtain ⟨G, g, off, e⟩ := h.ample.exists_rk (s.union r) t0 t1
    obtain ⟨V, l, v, o⟩ := On.exists_countable off
    refine ⟨S ∪ V, G, ⟨s.union v, by simp, by venn l⟩, g, On.inr o, e, fun {ι _ X K} x => ?_⟩
    have : 0 ≤ surplus S (1 - t) K := by simpa [rk_bot] using le_surplus (S := S) (Class.bot _) (1 - t) K
    linarith [rk_mono (inf_le_inf_right (G.pow ι) x.le), e ▸ rk_inf_pow (On.indep_compl (On.inr o) x.off).symm]
  obtain rfl | t0 := t0.eq_or_lt
  · exact start.mono d.le
  obtain ⟨n, big⟩ := exists_nat_ge (3 / δ)
  have pos : 0 < t ^ n / n := div_pos (pow_pos t0 n) (big.trans_lt' (by positivity))
  have all (m : ℕ) : ∀ η ≥ δ, t ≤ η + m * (t ^ n / n) → Good k S A t η := by
    induction m with
    | zero => exact fun η _ l => start.mono (by simpa using l)
    | succ m ih =>
      intro η l u; push_cast at u
      simpa using (ih (η + t ^ n / n) (by linarith) (by linarith)).improve h a p t0 (n := n) (((div_le_iff₀ d).1 big).trans (by gcongr; linarith))
  obtain ⟨m, l⟩ := exists_nat_ge (t / (t ^ n / n))
  exact all m δ le_rfl (by linarith [(div_le_iff₀ pos).1 l])

end Maass.Hall
