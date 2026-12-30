import Gln.GaussianModel.Ramanujan.Lattice.Forms
import Gln.GaussianModel.Ramanujan.Lattice.Minors

noncomputable section

namespace RamanujanBound

open Matrix Submodule Function Module Minors Pair

variable {F : Local} {k S : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n d r t a b : ℕ}

structure Pair.Embeds {ι : Type} (T : Set (Pair F k n)) (a b : ℕ) (c : ι → Marked F k n → k) : Prop where
  isForm (i : ι) : IsForm T a b (c i)
  ne {m : Marked F k n} : m.pair ∈ T → ∃ i, c i m ≠ 0
  inj {m m' : Marked F k n} : m.pair ∈ T → m'.pair ∈ T → (∀ i, c i m = c i m') → m.pair = m'.pair
  closed {S : Type} {A : Affine k F.p S} {χ : ι → S → k} : (∀ i, χ i ∈ A.ring) →
    A.Closed {s | (∃ i, χ i s ≠ 0) → ∃ m, m.pair ∈ T ∧ ∀ i, c i m = χ i s}
  reflect {S : Type} {A : Affine k F.p S} {m : S → Marked F k n} : (∀ s ∈ A.pts, (m s).pair ∈ T) →
    (∀ s ∈ A.pts, ∃ t : S → k, t s ≠ 0 ∧ ∀ i, t * c i ∘ m ∈ A.ring) → A.Pairs fun s => (m s).pair

namespace Plucker

variable (F k) in
def fr : k →+* k := Witt.frob (algebraMap F.𝔽 k) F.f

theorem fr_comp (x : S → k) : fr F k ∘ x = x ^ F.q := by rw [F.q_eq]; rfl

variable (g : GL (Fin n) F.K)

def lift (y : Fin n → F.W k) : Fin n → F.UnramifiedCompletion k := F.extendGL k g • (algebraMap _ _ ∘ y)

def red (x : Fin n → F.UnramifiedCompletion k) (i : Fin n) : k := (invFun (algebraMap (F.W k) _) (((F.extendGL k g⁻¹) • x) i)).res

abbrev lat (v : Fin d → Fin n → k) : F.WLat k n := .ofSub _ (F.extendGL k g) (span k (.range v))

variable {g} {x y : Fin n → F.UnramifiedCompletion k} {U V : Submodule k (Fin n → k)} {v : Fin d → Fin n → k} {w : Fin (d + 1) → Fin n → k} {m : Marked F k n}
  {z : Pair F k n} {A : Affine k F.p S}

theorem inv_smul_lift (y : Fin n → F.W k) : F.extendGL k g⁻¹ • lift g y = algebraMap _ _ ∘ y := by
  rw [map_inv]; exact inv_smul_smul (F.extendGL k g) _

@[simp] theorem red_lift (y : Fin n → F.W k) : red g (lift g y) = fun i => (y i).res := funext fun i => by
  rw [red, inv_smul_lift, Function.comp_apply, leftInverse_invFun (IsFractionRing.injective ..)]

theorem lift_mem {y : Fin n → F.W k} : lift g y ∈ (Lat.ofSub (F.W k) (F.extendGL k g) U).sub ↔ (fun i => (y i).res) ∈ U := Lat.smul_mem_ofSub y

theorem lift_sub (x y : Fin n → F.W k) (u : F.W k) : lift g x - u • lift g y = lift g (x - u • y) := by
  rw [lift, lift, lift, smul_comm, ← smul_sub]; congr 1; ext; simp [Algebra.smul_def]

theorem exists_lift (o : z.LiesOnComponent₂ (g • .std ..)) (h : x ∈ z.upper.sub) : ∃ y, lift g y = x :=
  (Lat.mem_std'.1 (Lat.mem_smul.1 (Lat.extend_smul_std (F := F) (k := k) ▸ o.2 h))).imp fun _ e => by rw [lift, e]; exact smul_inv_smul (F.extendGL k g) x

theorem mem_iff (o : z.LiesOnComponent₂ (g • .std ..)) (h : x ∈ z.upper.sub) : x ∈ (Lat.ofSub (F.W k) (F.extendGL k g) U).sub ↔ red g x ∈ U := by
  obtain ⟨y, rfl⟩ := exists_lift o h; rw [lift_mem, red_lift]

theorem red_mem {x : S → Fin n → F.UnramifiedCompletion k} (r : A.RegVec x) (h : ∀ s ∈ A.pts, ∃ y, lift g y = x s) (i) : (fun s => red g (x s) i) ∈ A.ring := by
  obtain ⟨w, -, m, e⟩ := (r.gl_smul (F.extendGL k g⁻¹) i).exists_part
  refine A.congr m fun s p => ?_
  obtain ⟨y, h⟩ := h s p
  rw [e s p (y i) (by dsimp only; rw [← h]; exact (congrFun (inv_smul_lift y) i).symm), ← h, red_lift]

theorem spanned {L : S → F.WLat k n} (h : ∀ s₀ ∈ A.pts, ∃ v : S → Fin d → Fin n → k, (∀ j i, (v · j i) ∈ A.ring) ∧
    (∀ s ∈ A.pts, lat g (v s) ≤ L s) ∧ L s₀ = lat g (v s₀)) : A.Spanned L := fun s₀ p x m => by
  obtain ⟨v, r, l, e⟩ := h s₀ p
  obtain ⟨y, u, rfl⟩ := Lat.mem_ofSub.1 (e ▸ m)
  obtain ⟨c, e⟩ := (mem_span_range_iff_exists_fun k).1 u
  let ξ s i : F.W k := .teich _ (∑ j, c j * v s j i)
  refine ⟨fun s => lift g fun i => ξ s i + (y i - ξ s₀ i), .gl_smul (fun i => ?_) _, fun s p => l s p (lift_mem.2 ?_), by simp only [add_sub_cancel]; rfl⟩
  · exact ((Affine.reg_teich (fun_sum_mem fun j => A.ring.smul_mem (r j i) (c j))).add (Affine.reg_const _)).congr fun _ _ => (map_add ..).symm
  · refine (mem_span_range_iff_exists_fun k).2 ⟨c, funext fun i => ?_⟩
    simp [ξ, show (y i).res = _ from (congrFun e i).symm]

theorem frob_lat : (lat g v).frob = lat g (fr F k ∘ v ·) := by
  refine le_antisymm (Lat.frob_ofSub_le.2 fun x m => fr_comp (F := F) x ▸ comp_mem_span _ (fun i => subset_span ⟨i, rfl⟩) m) ?_
  rw [Lat.frob_ofSub, Lat.ofSub_le_ofSub]
  exact span_mono (Set.range_subset_iff.2 fun i => ⟨_, subset_span ⟨i, rfl⟩, (fr_comp _).symm⟩)

theorem level_lat : (lat g v).level = (g • Lat.std F.O F.K n).level - n + d ↔ LinearIndependent k v := by
  rw [Lat.level_ofSub, ← Lat.extend_smul_std, Lat.level_map, linearIndependent_iff_card_eq_finrank_span, eq_comm]; simp [Set.finrank]

theorem exists_lat {L : F.WLat k n} (l : L.level = (g • Lat.std F.O F.K n).level - n + d) (e : L = .ofSub _ (F.extendGL k g) U) :
    ∃ v : Fin d → Fin n → k, L = lat g v := by
  rw [e, Lat.level_ofSub, ← Lat.extend_smul_std, Lat.level_map] at l
  let b := finBasisOfFinrankEq k U (n := d) (by omega)
  exact ⟨U.subtype ∘ b, by rw [lat, Set.range_comp, span_image, b.span_eq, map_subtype_top, e]⟩

theorem alt_scale (o : z.LiesOnComponent₂ (g • .std ..)) (p : x ∈ z.upper.sub) (q : y ∈ z.upper.sub) {u : F.W k} (h : y - u • x ∈ (lat g v).sub)
    (ω : Alt k n (d + 1)) : ω (vecCons (red g y) v) = u.res * ω (vecCons (red g x) v) := by
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (exists_lift o p) (exists_lift o q)
  rw [lift_sub, lift_mem] at h
  rw [← zero_add (_ * _), ← alt_eq_zero ω h (w := v) fun i => subset_span ⟨i, rfl⟩, ← smul_eq_mul, ← ω.map_vecCons_smul, ← ω.map_vecCons_add]
  congr 2; ext; simp

variable (g a) in
def basic (P : Fin r → Alt k n d) (Q : Fin t → Alt k n (d + 1)) (m : Marked F k n) : k :=
  Classical.epsilon fun c => ∀ v, lat g v ≤ m.pair.lower → ∀ ω : Alt k n (d + 1),
    c * ω (vecCons (red g m.y) (fr F k ∘ v ·)) ^ a = ω (vecCons (red g m.x) v) ^ a * ((∏ l, P l v) * ∏ l, Q l (vecCons (red g m.x) v))

variable (lev : (g • Lat.std F.O F.K n).level + d = n)
include lev

theorem exists_bases (o : z.LiesOnComponent₂ (g • .std ..)) : ∃ (v : Fin d → Fin n → k) (w : Fin (d + 1) → Fin n → k), z.lower = lat g v ∧ z.upper = lat g w := by
  obtain ⟨U, V, _, _, _, _, e⟩ := on_iff_ofSub.1 o
  exact exists_and_exists_comm.1 ⟨exists_lat (by simp; omega) congr(($e.symm).lower), exists_lat (by simp; omega) congr(($e.symm).upper)⟩

theorem independent_lower (e : z.lower = lat g v) : LinearIndependent k v := (level_lat (g := g)).1 (by simp [← e]; omega)

theorem independent_upper (e : z.upper = lat g w) : LinearIndependent k w := (level_lat (g := g)).1 (by simp [← e]; omega)

theorem upper_eq (o : m.pair.LiesOnComponent₂ (g • .std ..)) (e : m.pair.lower = lat g v) :
    m.pair.upper = lat g (vecCons (red g m.x) v) ∧ m.pair.upper = lat g (vecCons (red g m.y) (fr F k ∘ v ·)) := by
  obtain ⟨-, w, -, u⟩ := exists_bases lev o
  have key {v : Fin d → Fin n → k} {x L} (e : L = lat g v) (z : L.level = 0) (l : L ≤ m.pair.upper) (p : x ∈ m.pair.upper.sub) (q : x ∉ L.sub) :
      m.pair.upper = lat g (vecCons (red g x) v) := by
    rw [e, mem_iff o p] at q
    rw [e, u, Lat.ofSub_le_ofSub] at l
    rw [u, Lat.ofSub_inj]
    exact (span_eq_of_independent (linearIndependent_finCons.2 ⟨(level_lat (g := g)).1 (by rw [← e]; omega), q⟩)
      (Fin.cases ((mem_iff o p).1 (u.le p)) fun i => l (subset_span ⟨i, rfl⟩))).symm
  exact ⟨key e (by simp) m.pair.le m.marks.1 m.marks.3, key (by rw [e, frob_lat]) (by simp) m.pair.frob_le m.marks.2 m.marks.4⟩

theorem exists_ratio (o : m.pair.LiesOnComponent₂ (g • .std ..)) (e : m.pair.lower = lat g v) : ∃ u ≠ 0,
    (∀ ω : Alt k n (d + 1), ω (vecCons (red g m.x) v) = u * ω (vecCons (red g m.y) (fr F k ∘ v ·))) ∧
      ∃ ω : Alt k n (d + 1), ω (vecCons (red g m.y) (fr F k ∘ v ·)) ≠ 0 := by
  obtain ⟨p, q⟩ := upper_eq lev o e
  obtain ⟨u, h, -⟩ := exists_factor fun i => (Lat.ofSub_inj.1 (p.symm.trans q)).le (subset_span ⟨i, rfl⟩)
  obtain ⟨I, z⟩ := exists_minor (independent_upper lev p)
  rw [h, mul_ne_zero_iff] at z
  exact ⟨u, z.1, h, _, z.2⟩

variable (sum : a + r + t = F.q * a) {P : Fin r → Alt k n d} {Q : Fin t → Alt k n (d + 1)}
include sum

theorem basic_spec (o : m.pair.LiesOnComponent₂ (g • .std ..)) : ∀ v, lat g v ≤ m.pair.lower → ∀ ω : Alt k n (d + 1),
    basic a g P Q m * ω (vecCons (red g m.y) (fr F k ∘ v ·)) ^ a =
      ω (vecCons (red g m.x) v) ^ a * ((∏ l, P l v) * ∏ l, Q l (vecCons (red g m.x) v)) := by
  obtain ⟨v, -, e, -⟩ := exists_bases lev o
  obtain ⟨u, -, h, -⟩ := exists_ratio lev o e
  refine Classical.epsilon_spec (p := fun c => ∀ v, lat g v ≤ m.pair.lower → ∀ ω : Alt k n (d + 1), c * ω (vecCons (red g m.y) (fr F k ∘ v ·)) ^ a =
    ω (vecCons (red g m.x) v) ^ a * ((∏ l, P l v) * ∏ l, Q l (vecCons (red g m.x) v)))
    ⟨u ^ a * ((∏ l, P l v) * ∏ l, Q l (vecCons (red g m.x) v)), fun w l ω => ?_⟩
  obtain ⟨c, p, q⟩ := exists_factor (w := w) fun i => Lat.ofSub_le_ofSub.1 (l.trans e.le) (subset_span ⟨i, rfl⟩)
  simp only [← AlternatingMap.curryLeft_apply_apply, p, q, Finset.prod_mul_distrib, Fin.prod_const] at h ⊢
  rw [h, show fr F k c = c ^ F.q by rw [F.q_eq]; rfl, mul_pow, ← pow_mul, ← sum]; ring

theorem basic_eq (o : m.pair.LiesOnComponent₂ (g • .std ..)) (e : m.pair.lower = lat g v) (e' : m.pair.upper = lat g w) :
    ∃ κ ≠ 0, ∀ (P : Fin r → Alt k n d) (Q : Fin t → Alt k n (d + 1)), basic a g P Q m = κ * ((∏ l, P l v) * ∏ l, Q l w) := by
  obtain ⟨u, z, h, ω, y⟩ := exists_ratio lev o e
  have p := (upper_eq lev o e).1
  obtain ⟨c, q, -⟩ := exists_factor fun i => (Lat.ofSub_inj.1 (p.symm.trans e')).le (subset_span ⟨i, rfl⟩)
  obtain ⟨I, x⟩ := exists_minor (independent_upper lev p)
  refine ⟨u ^ a * c ^ t, by simp [z, left_ne_zero_of_mul (q _ ▸ x)], fun P Q => mul_right_cancel₀ (pow_ne_zero a y) ?_⟩
  rw [basic_spec lev sum o v e.ge, h]; simp only [q, Finset.prod_mul_distrib, Fin.prod_const]; ring

theorem isForm_basic : IsForm {z | z.LiesOnComponent₂ (g • .std ..)} a (a + t) (basic a g P Q) where
  weight m m' u u' o p x y := by
    obtain ⟨v, -, e, -⟩ := exists_bases lev o
    obtain ⟨-, -, -, ω, z⟩ := exists_ratio lev (m := m') (p ▸ o) (p ▸ e)
    have h := basic_spec lev sum (P := P) (Q := Q) o v e.ge ω
    refine mul_right_cancel₀ (pow_ne_zero a z) ((basic_spec lev sum (p ▸ o) v (p ▸ e.ge) ω).trans ?_)
    rw [e] at x y; rw [frob_lat] at y
    simp only [alt_scale o m.marks.1 (p ▸ m'.marks.1) x, alt_scale o m.marks.2 (p ▸ m'.marks.2) y, Finset.prod_mul_distrib, Fin.prod_const,
      mul_pow] at z ⊢
    rw [mul_mul_mul_comm (_ / _), h, div_mul_cancel₀ _ (pow_ne_zero _ (left_ne_zero_of_mul z))]; ring
  regular {S A m} f o := A.of_local fun s₀ p => by
    obtain ⟨v, -, e, -⟩ := exists_bases lev (o s₀ p)
    obtain ⟨-, -, -, ω, z⟩ := exists_ratio lev (o s₀ p) e
    choose x r l h using fun j => f.lower.spanned s₀ p (x := lift g fun i => .teich _ (v j i)) (by
      rw [e, lift_mem]; exact subset_span ⟨j, rfl⟩)
    replace r j := red_mem (g := g) (r j) fun s p => exists_lift (o s p) ((m s).pair.le (l j s p))
    have X := red_mem (g := g) f.x fun s p => exists_lift (o s p) (m s).marks.1
    have Y := red_mem (g := g) f.y fun s p => exists_lift (o s p) (m s).marks.2
    refine ⟨_, pow_mem (alt_cons_mem ω Y (v := fun s j => fr F k ∘ red g (x j s)) fun j i => pow_mem (r j i) _) a,
      A.congr (mul_mem (pow_mem (alt_cons_mem ω X r) a) (mul_mem (fun_prod_mem (I := .univ) fun l => alt_mem (P l) r)
        (fun_prod_mem (I := .univ) fun l => alt_cons_mem (Q l) X r))) fun s p => ?_, pow_ne_zero _ (by simpa [h] using z)⟩
    refine (basic_spec lev sum (o s p) _ ?_ ω).symm.trans (mul_comm ..)
    obtain ⟨v, -, e, -⟩ := exists_bases lev (o s p)
    rw [e, Lat.ofSub_le_ofSub, span_le, Set.range_subset_iff]
    exact fun j => (mem_iff (o s p) ((m s).pair.le (l j s p))).1 (e.le (l j s p))

omit sum in
theorem embeds (sum : a + (r + 1) + (t + 1) = F.q * a) : Embeds {z : Pair F k n | z.LiesOnComponent₂ (g • .std ..)} a (a + (t + 1))
    fun I : Index n d r × Index n (d + 1) t => basic a g (minor ∘ I.1) (minor ∘ I.2) := by
  let c (I : Index n d r × Index n (d + 1) t) : Marked F k n → k := basic a g (minor ∘ I.1) (minor ∘ I.2)
  have ne {m : Marked F k n} (o : m.pair.LiesOnComponent₂ (g • .std ..)) : ∃ I, c I m ≠ 0 := by
    obtain ⟨v, w, e, e'⟩ := exists_bases lev o
    obtain ⟨κ, z, h⟩ := basic_eq lev sum o e e'
    obtain ⟨⟨I, x⟩, J, y⟩ := And.intro (exists_minor (independent_lower lev e)) (exists_minor (independent_upper lev e'))
    exact ⟨⟨fun _ => I, fun _ => J⟩, by simp [c, h, x, y, z]⟩
  have key {m : Marked F k n} (o : m.pair.LiesOnComponent₂ (g • .std ..)) (u : k) (h) :
      letI v := rows (fun I => u * c (I, h.2) m) h.1; letI w := rows (fun J => u * c (h.1, J) m) h.2
      (lat g v ≤ m.pair.lower ∧ lat g w ≤ m.pair.upper) ∧ (u * c h m ≠ 0 → m.pair.lower = lat g v ∧ m.pair.upper = lat g w) := by
    obtain ⟨v, w, e, e'⟩ := exists_bases lev o
    obtain ⟨κ, -, b⟩ := basic_eq lev sum o e e'
    replace b (I) : u * c I m = u * κ * mon I v w := by simp [c, b, mon, mul_assoc]
    obtain ⟨⟨p, x⟩, q, y⟩ := And.intro (left_spec b h) (right_spec b h)
    simp only [e, e', Lat.ofSub_le_ofSub, Lat.ofSub_inj, span_le, Set.range_subset_iff]
    exact ⟨⟨p, q⟩, fun z => ⟨(span_eq_of_independent (independent (x ▸ pow_ne_zero _ z)) p).symm,
      (span_eq_of_independent (independent (y ▸ pow_ne_zero _ z)) q).symm⟩⟩
  refine ⟨fun _ => isForm_basic lev sum, ne, fun {m m'} o o' (e : ∀ I, c I m = c I m') => ?_, fun {S A χ} h => ?_, fun {S A m} o h => ?_⟩
  · obtain ⟨h, z⟩ := ne o
    obtain ⟨p, q⟩ := And.intro ((key o 1 h).2 (by simpa)) ((key o' 1 h).2 (by simpa [← e]))
    ext1 <;> simp only [p, q, e]
  · refine (closed_inCone (fr F k) (fun _ h => pow_mem h _) h).congr fun s _ => ⟨?_, fun h => ?_⟩
    · rintro ⟨κ, v, w, l, e⟩ ⟨I, z⟩
      simp only [e, mon, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff] at z
      have i := finrank_span_eq_card (independent (z.2.1 0))
      have j := finrank_span_eq_card (independent (z.2.2 0))
      let y := Pair.ofSub g (span_le.2 (Set.range_subset_iff.2 (l · |>.1))) (fun x m => fr_comp (F := F) x ▸ comp_mem_span _ (l · |>.2) m)
        (by simpa [i]) (by simp [i, j])
      have o : y.LiesOnComponent₂ (g • .std ..) := on_iff_ofSub.2 ⟨_, _, _, _, _, _, rfl⟩
      obtain ⟨κ', z', b⟩ := basic_eq lev sum (m := y.mark) (v := v) (w := w) o rfl rfl
      obtain ⟨m, u, s, x⟩ := y.mark.exists_rescale (div_ne_zero z.1 z') (b := a + (t + 1)) (by omega)
      refine ⟨m, s.pair ▸ o, fun I => ?_⟩
      rw [s.eq (isForm_basic lev sum).1 o, x, b, show χ I _ = _ from e I]; simp [mon]; field_simp
    · by_cases! z : ∀ I, χ I s = 0
      · exact ⟨0, 0, 0, by simp [funext_iff], by simpa only [zero_mul]⟩
      obtain ⟨m, o, h⟩ := h z
      obtain ⟨v, w, e, e'⟩ := exists_bases lev o
      obtain ⟨κ, -, b⟩ := basic_eq lev sum o e e'
      have l := And.intro m.pair.le m.pair.frob_le
      simp only [e, e', frob_lat, Lat.ofSub_le_ofSub, span_le, Set.range_subset_iff] at l
      exact ⟨κ, v, w, forall_and.2 l, fun I => (h I).symm.trans (b ..)⟩
  · choose! u z r using h
    constructor <;> [apply spanned (g := g) (d := d); apply spanned (g := g) (d := d + 1)] <;> intro s₀ p <;> obtain ⟨h, y⟩ := ne (o s₀ p)
    · exact ⟨fun s => rows (fun I => u s₀ s * c (I, h.2) (m s)) h.1, fun _ _ => r s₀ p _, fun s p => (key (o s p) ..).1.1,
        ((key (o s₀ p) ..).2 (mul_ne_zero (z s₀ p) y)).1⟩
    · exact ⟨fun s => rows (fun J => u s₀ s * c (h.1, J) (m s)) h.2, fun _ _ => r s₀ p _, fun s p => (key (o s p) ..).1.2,
        ((key (o s₀ p) ..).2 (mul_ne_zero (z s₀ p) y)).2⟩

end Plucker

theorem Pair.exists_embeds (l : a < b) (l' : b < F.q * a) (B : Lat F.O F.K n) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → Marked F k n → k), Embeds {z | z.LiesOnComponent₂ B} a b c := by
  by_cases! h : ∃ z : Pair F k n, z.LiesOnComponent₂ B
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) F.K) (Lat.std ..) B
    obtain ⟨d, e⟩ := Int.le.dest (Finset.mem_Icc.1 h.choose_spec.level_mem).2
    obtain ⟨⟨t, rfl⟩, r, _⟩ := And.intro (Nat.exists_eq_add_of_lt l) (Nat.exists_eq_add_of_lt l')
    exact ⟨_, inferInstance, _, Plucker.embeds (r := r) e (by omega)⟩
  · exact ⟨Empty, inferInstance, nofun, nofun, fun o => (h _ o).elim, fun o => (h _ o).elim, by simp [Affine.Closed],
      fun o _ => ⟨fun s p => (h _ (o s p)).elim, fun s p => (h _ (o s p)).elim⟩⟩

end RamanujanBound
