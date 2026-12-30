import Gln.GaussianModel.RankTwo.Heights.Sections.Basic
import Gln.GaussianModel.MaassForms.Variety.Hull.Minimiser

namespace RankTwoForms.Heights.Legs.Sections
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {𝓛 : Legs S j} {ι : Type} [Finite ι] {U V : Set Site} {N A X Y J : E.Sub ι} {B : (Fun E).Sub ι} {C M H Λ b v δ η ε : ℝ} (h : 𝓛.Sections C)
include h

theorem solve (x : 𝓛.neutral X) (y : 𝓛.neutral Y) (s : 𝓛.BothSizesLeCost (η * v) J) (oX : On U X) (oY : On U Y) (oJ : On U J) (u : U ⊆ V) (c : V.Countable)
    (d : 0 < δ) (l : δ ≤ v) (m : v ≤ M) (n : 0 < η) (e : 0 < ε) :
    ∃ T Z Γ R, Disjoint V T ∧ 𝓛.Scalar T (C * (M * v / δ)) Z ∧ 𝓛.neutral Γ ∧ 𝓛.neutral R ∧ On (U ∪ T) Γ ∧ On (U ∪ T) R ∧ Γ ≤ X ∧ Γ ⊔ Y = R ⊔ Y ∧
      𝓛.Obeys T Z M ε R J ∧ exc (X ⊓ (Y ⊔ J)) (Γ ⊔ Z.pow ι) ≤ (1 - rk Z) * η ∧ ∀ θ ≥ δ,
        𝓛.MeanLe (fun u => len (lat (𝓛.emb u X) ⊓ (lat (𝓛.emb u Y) ⊔ sub (𝓛.emb u J))) (𝓛.embeddedLattice Z Γ u ⊔ ball θ)) ((1 - rk Z) * (η * θ)) := by
  have key {L : Lin} (X Y J : L.Sub ι) : X ⊓ (Y ⊔ J) ≤ (X.prod Y ⊓ J.comap (.fst - .snd)).map .fst := fun x m => by
    obtain ⟨a, y, b, j, rfl⟩ := mem_sup.1 (mem_inf.1 m).2
    exact mem_map_fst.2 ⟨a, rel_inf.2 ⟨rel_prod.2 ⟨(mem_inf.1 m).1, y⟩, by simpa [Lin.Sub.Rel, ← Pi.add_def]⟩⟩
  obtain ⟨T, Z, Γ, t, z, -, g, le, o, b, f⟩ := h.fills (N := X.prod Y) (A := X.prod Y ⊓ J.comap (.fst - .snd)) (Class.prod _ x y) inf_le_left
    (((Sizes.BothSizesLeCost.neutral (Class.prod _ x y)).inf (s.comap _)).mono (zero_add _).le) (by sites) (by sites) u c d l m n e
  have oZ := z.on_sites
  have r := z.pos
  refine ⟨T, Z, Γ.map .fst, Γ.map (.fst - .snd), t, z, 𝓛.neutral.map g, 𝓛.neutral.map g, by sites, by sites, ?_, ?_, fun B a o s => ?_, ?_, fun θ q => ?_⟩
  · exact map_le_iff.2 (le.trans inf_le_left)
  · have k {w} (m : w ∈ Γ) : Mat.snd.app w ∈ Y := mem_comap.1 ((le.trans inf_le_right) m)
    refine le_antisymm (sup_le (map_le_iff.2 fun w m => ?_) le_sup_right) (sup_le (map_le_iff.2 fun w m => ?_) le_sup_right)
    · exact mem_comap.2 (mem_sup.2 ⟨_, mem_map.2 ⟨w, m, rfl⟩, _, k m, by simp⟩)
    · exact mem_comap.2 (mem_sup.2 ⟨_, mem_map.2 ⟨w, m, rfl⟩, _, neg_mem (k m), by simp [sub_eq_add_neg]⟩)
  · refine le_trans ?_ ((b (B := B.comap (.fst - .snd)) (by sites) (s.comap _)).trans ?_)
    · grw [Hom.map_map, ← excess_map_le₃ (.fst - .snd : Mat (ι ⊕ ι) ι) (Fun.const E Γ), Lin.Sub.map_sup, map_le_iff.2 (le_refl (B.comap _)), Heights.Sections.map_pow_le]
    · grw [Hom.map_inf, inf_le_right, Hom.map_comap, excess_comap_le₄]
  · grw [← f.generic, key, ← excess_map_le₃ (.fst : Mat (ι ⊕ ι) ι) (_ ⊓ _), Lin.Sub.map_sup, Heights.Sections.map_pow_le]
  · refine (f.mean q).mono (fun u => ?_) (bdd_len (fun _ => inf_le_left.trans (lat_le_ball _)) fun _ => le_sup_right)
    refine (len_mono ?_ (𝓛.map_relationLattice_le .fst u θ) (by within)).trans (len_map_le (.fst : Mat (ι ⊕ ι) ι) (lat _) _)
    simpa [← lat_inf_sub] using key (lat (𝓛.emb u X)) (lat (𝓛.emb u Y)) (sub (𝓛.emb u J))

theorem fills_values (k : 𝓛.neutral N) (i : A ≤ N) (s : 𝓛.BothSizesLeCost (η * v) A) (sB : 𝓛.Sized 1 b (Fun.const E N ⊓ B)) (p : 0 < Λ)
    (full : ∀ X, Λ * exc (Fun.const E A) (B ⊔ Fun.const E X) ≤ exc A X) (oN : On U N) (oA : On U A) (oB : On U B) (u : U ⊆ V) (c : V.Countable)
    (d : 0 < δ) (l : δ ≤ v) (m : v ≤ M) (n : 0 < η) (e : 0 < ε) :
    ∃ T Z Γ, Disjoint V T ∧ 𝓛.Scalar T (C * (M * v / δ)) Z ∧ 𝓛.neutral Γ ∧ Γ ≤ N ∧ On (U ∪ T) Γ ∧ 𝓛.Obeys T Z M ε Γ A ∧ 𝓛.Fills Z δ η Γ A ∧
      exc (Fun.const E Γ) (B ⊔ Fun.const E A ⊔ (Fun.const E Z).pow ι) ≤ (1 - rk Z) * (2 * η / Λ + (b + C * v * exc (Fun.const E N) B) / M + ε) := by
  have v0 := d.trans_le l
  obtain ⟨T', Z', Γ', t', z', w, g', le', o', b', f'⟩ := h.fills (ε := ε / 3) k i s oN oA u c d l (le_max_left v (η * v / (ε / 3))) n (by positivity)
  have r' := z'.pos
  obtain ⟨T, Z, Γ, t, z, -, g, le, o, ob, f⟩ := h.fills (V := V ∪ T') (ε := (1 - rk Z') * (ε / 3)) k i s oN oA (by sites) (c.union z'.countable) d l m n
    (by positivity)
  have r := z.pos
  refine ⟨T, Z, Γ, by sites, z, g, le, o, ob.mono (v0.trans_le m) le_rfl (by nlinarith [rk_nonneg Z']), f, ?_⟩
  have near := b'.excess_le_of_bothSizesLe (X := A) (by sites) s
  grw [excess_self₃, ← le_max_right v, div_div_cancel₀ (by positivity), ← (Fun.const E).excess_hom_eq, Hom.map_sup, Lax.map_pow] at near
  have low := (le_div_iff₀' p).2 ((full _).trans f'.generic)
  have size := (sB.mul_pow (T := U) (N' := ⊤) w k 𝓛.neutral.top inf_le_left (by simp) oN (Class.inf _ (by simpa) oB) (by simp)
    (by simp; sites [z'.on_sites])).sup_neutral g'
  have ⟨_, _, _, _, _, _⟩ : On U (Fun.const E N) ∧ On U (Fun.const E A) ∧ On (U ∪ T) (Fun.const E Γ) ∧ On (U ∪ T') (Fun.const E Γ') ∧
    On T (Fun.const E Z) ∧ On T' (Fun.const E Z') := by simp [oN, oA, o, o', z.on_sites, z'.on_sites]
  simp only [Hom.map_sup, Lax.map_pow, Lax.map_top, pow_top, inf_top_eq, rk_top, Nat.card_unique, Nat.cast_one, (Fun.const E).rk_eq] at low size
  rw [← (Fun.const E).rk_eq N, ← excess_eq_rank_sub_rank_inf₂] at size
  set D := B ⊔ (Fun.const E Γ' ⊔ (Fun.const E Z').pow ι) with hD
  have oD : On (U ∪ T') D := by rw [hD]; sites
  have eq : Fun.const E N ⊓ B ⊔ Fun.const E N ⊓ (Fun.const E Z').pow ι ⊔ Fun.const E Γ' = Fun.const E N ⊓ D := by
    rw [inf_comm _ (Lin.Sub.pow ..), ← sup_inf_assoc_of_le _ inf_le_left, inf_sup_pow (by sites) (by sites), inf_comm, ← inf_assoc, inf_sup_self,
      inf_sup_assoc_of_le _ ((Fun.const E).mono le'), hD]
    ac_rfl
  have main := ob (by sites) (eq ▸ size)
  rw [show exc (Fun.const E A) (Fun.const E N ⊓ D) = exc (Fun.const E A) D by
    simp only [excess_eq_rank_sub_rank_inf₂, ← inf_assoc, ← Hom.map_inf, inf_of_le_left i]] at main
  grw [inf_le_right, low] at main
  have x := excess_sup_pow₂ (X := Fun.const E Γ) (X' := B ⊔ Fun.const E A ⊔ (Fun.const E Z).pow ι) (Q := Fun.const E Z') (by sites) (by sites)
  have y := excess_sup_pow₂ (X := D) (X' := B ⊔ (Fun.const E A ⊔ (Fun.const E Z').pow ι)) (Q := Fun.const E Z) (by sites) (by sites)
  have a := excess_triangle₄ (Fun.const E Γ) (D ⊔ (Fun.const E Z).pow ι) (B ⊔ (Fun.const E A ⊔ (Fun.const E Z').pow ι) ⊔ (Fun.const E Z).pow ι)
  have q : exc D (B ⊔ (Fun.const E A ⊔ (Fun.const E Z').pow ι)) ≤ _ := (excess_sup_sup ..).trans (add_le_add le_rfl (excess_sup_le₂ ..))
  rw [(Fun.const E).rk_eq] at x y
  rw [excess_self₃, excess_eq_zero₂.2 le_sup_right] at q
  rw [y, show exc (Fun.const E Γ) (B ⊔ _ ⊔ _) = _ from .trans (by simp only [exc]; congr 2 <;> ac_rfl) x] at a
  exact le_of_mul_le_mul_right (by linear_combination a + main + (1 - rk Z) * (q + near)) r'

theorem exists_near_minimiser (k : 𝓛.neutral N) (sB : ∀ i, 𝓛.Sized i (H * exc (Fun.const E N) B) (Fun.const E N ⊓ B)) (r : 0 < exc (Fun.const E N) B)
    (oN : On U N) (oB : On U B) (u : U ⊆ V) (c : V.Countable) (h0 : 0 < H) (p : 0 < Λ) (n : 0 < η) (n1 : η ≤ 1) :
    ∃ T Z Γ, Disjoint V T ∧ 𝓛.Scalar T (9 * C ^ 2 * H / η ^ 3) Z ∧ 𝓛.neutral Γ ∧ Γ ≤ N ∧ On (U ∪ T) Γ ∧
      exc N (Γ ⊔ Z.pow ι) + Λ * exc (Fun.const E Γ) (B ⊔ (Fun.const E Z).pow ι) ≤
        (1 - rk Z) * (rawHull (surface S j).const Λ (Fun.const E N) B + 7 * η * Λ * exc (Fun.const E N) B) := by
  obtain ⟨Λ', ⟨lo, hi⟩, J, i, m, o, s⟩ := Sizes.exists_minimiser_near k sB p n n1
  set ρ := exc (Fun.const E N) B
  have c1 := h.one_le
  set v := 9 * H / η ^ 2 with hv
  have v0 : 0 < v := by positivity
  have l : H ≤ C * v := by grw [← c1, one_mul, hv, n1]; linarith
  obtain ⟨T, Z, Γ, t, z, g, le, oΓ, -, f, a⟩ := h.fills_values (η := η * Λ * ρ) (v := v) (M := C * v / η) (ε := η * ρ) k i
    (fun i => (s i).mono (le_of_eq (by rw [hv]; field_simp))) (sB 1) p
    (fun X => by grw [lo]; exacts [by simpa using m.mul_exc_sup_le_exc (const_mem S j X), exc_nonneg ..]) oN (o U oN oB) oB u c v0 le_rfl
    (by grw [← c1, n1]; simp) (by positivity) (by positivity)
  refine ⟨T, Z, Γ, t, z.mono (le_of_eq (by rw [hv]; field_simp)), g, le, oΓ, ?_⟩
  have r := z.pos
  have ⟨_, _⟩ : On U (Fun.const E J) ∧ On T (Fun.const E Z) := by simp [o U oN oB, z.on_sites]
  have b := excess_triangle₄ (Fun.const E Γ) (B ⊔ Fun.const E J ⊔ (Fun.const E Z).pow ι) (B ⊔ (Fun.const E Z).pow ι)
  rw [excess_sup_pow₂ (by sites) (by sites), (Fun.const E).rk_eq, show exc (B ⊔ Fun.const E J) B = exc (Fun.const E J) B by simp [exc, sup_comm]] at b
  grw [l, show 2 * (η * Λ * ρ) / Λ + (C * v * ρ + C * v * ρ) / (C * v / η) = 4 * η * ρ by field_simp; ring] at a
  have x := (m.eq.ge.trans (unnormalisedHull_mono m.nonneg hi le_rfl le_rfl)).trans (price_rawHull_le_add_sub_mul_excess m.source p.le (lo.trans hi))
  have y := excess_triangle₄ N (J ⊔ Z.pow ι) (Γ ⊔ Z.pow ι)
  have w := excess_sup_pow₂ (X := N) (X' := J) (Q := Z) (by sites [z.on_sites]) (by sites [z.on_sites, o U oN oB])
  have e (X Y : E.Sub ι) : exc (X ⊔ Z.pow ι) (Y ⊔ Z.pow ι) = exc X (Y ⊔ Z.pow ι) := by simp only [exc]; congr 2; ac_rfl
  rw [e] at y w
  rw [(Fun.const E).excess_hom_eq] at x
  linear_combination y + w + f.generic + Λ * (a + b) + (1 - rk Z) * (x + mul_le_mul_of_nonneg_right lo (exc_nonneg (Fun.const E J) B))

end RankTwoForms.Heights.Legs.Sections
