import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GenericFibre.TotalSpace
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.RationalValues
import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Negligible

noncomputable section
namespace FormsAsCovers.Blur.Bridge
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology FormsAsCovers.Blur.True 𝔸
open FormsAsCovers.Powers hiding Link
open GaussianFoundations.Laurent (Op OpHom UltraPower)
open Grand.Variety (late emb ev od tens excess)
open Grand.Volume (vol)
open Grand.Toric (points seg)
open Hodge (bell)
open Periods (exponents include' toFactor Narrow IsTotal degree ζ)
open scoped Pointwise Grand.Volume GaussianFoundations.Laurent

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {V : Submodule ℚ (Test (Fin n) ℝ)} {δ δ' : ℝ} {t : ℚ}

local notation "Ω" => Op (Sht (matrices L) n)

variable {𝓔 : Ground L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))}
  (M : HodgeModel 𝓔 𝓖 𝔾 V stable A) {C : Cone (Sht.Ground L n) (Op (Sht (matrices L) n)) V} {j : C.G →ₒ M.X.F}

theorem ofFEmb_id (a : Ω) : OpHom.ofFEmb (.id _) a = a := Op.graph_inj.1 (by simp)

theorem image_mem_span {K K' F F' : Type} [Laurent.OpField K] [Laurent.OpField K'] [Laurent.OpField F] [Laurent.OpField F'] [Variety.Consts K F] [Variety.Consts K' F']
    (φ : F →ₒ F') (h : ∀ a, φ (emb K F a) ∈ Set.range (emb K' F')) {S S' s} (l : Set.MapsTo φ S S') (m : s ∈ Submodule.span Kᵐᵒᵖ S) : φ s ∈ Submodule.span K'ᵐᵒᵖ S' := by
  induction m using Submodule.span_induction with
  | mem _ m => exact Submodule.subset_span (l m)
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c s _ m =>
    obtain ⟨a, e⟩ := h c.unop
    change φ (s * emb K F c.unop) ∈ _
    rw [map_mul, ← e]; exact Submodule.smul_mem _ (MulOpposite.op a) m

theorem IsFlow.const {c φ} (h : IsFlow C c φ) (p : 0 < c) (a) : φ (emb (Sht.Ground L n) C.G a) ∈ Set.range (emb (Sht.Ground L n) C.G) := by
  obtain ⟨ψ, e⟩ := exists_constHom ((Periods.scaling L n).emb_mem (Rat.cast_pos.2 p))
  exact ⟨ψ a, by rw [← C.out.adjoins.tower a, h.1, e, C.out.adjoins.tower]⟩

theorem countable_scalars (a) : (M.X.tower.scalars a).Countable := by
  obtain ⟨R, 𝓢, e, f, i, H, -, -, made⟩ := M.made
  obtain ⟨Θ, J, U, B, f, -, -, -, -, -, e, -⟩ := made
  have := M.countable
  have := Function.Injective.countable (f := include' V) fun _ _ h => Subtype.ext (Exponent.ext (congrArg Subtype.val h))
  rw [e]; exact (Set.to_countable _).image _

variable (je : ∀ a, j (emb (Op (Sht (matrices L) n)) C.G a) = emb _ M.X.F a) (jx : ∀ v, j (C.x v) = M.x v)

include je in
theorem const_mem (a) : j (emb (Sht.Ground L n) C.G a) ∈ Set.range (emb (Op 𝓔.k.lin) M.X.F) := by
  obtain ⟨ψ, e⟩ : ∃ ψ : Sht.Ground L n →+* Op 𝓔.k.lin, ∀ a, OpHom.ofFEmb (.id _) (emb _ Ω a) = emb _ Ω (ψ a) := exists_constHom fun m => 𝓔.const m
  exact ⟨ψ a, by rw [← C.out.adjoins.tower, je, ← M.adjoins.tower, ← e, ofFEmb_id]⟩

include je jx in
theorem exists_narrow (p : 0 < δ) : ∃ η > 0, ∀ N, Narrow 𝓖 C η N → narrowOf (𝓔.fibre 𝓖) (toFactor 𝓖 V) (fun ψ => M.x (include' V ψ)) δ (j '' N) := by
  refine (exists_tinySet_map (𝓕 := fun _ : Unit => 𝓖.factor) (fun u : Unit => u) p).imp fun η => .imp_right fun h N ⟨g, t, fin, sub, tiny⟩ =>
    ⟨g, t, fin, ?_, tiny.mono fun i k => ?_⟩
  · rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
    obtain ⟨p, m, e⟩ := sub ⟨s, m, rfl⟩
    exact ⟨p, m, by simpa only [map_mul, je, jx, map_smul] using! congrArg j e⟩
  have e : (𝓔.fibre 𝓖).unit = (Periods.total 𝓖).unit := funext fun _ => by rw [Compositum.unit, Compositum.unit, 𝓔.word_eq, Periods.total_word]
  have := h (𝓑 := Periods.total 𝓖) (𝓚 := 𝓔.fibre 𝓖) ⟨.id _, fun m => 𝓔.const m, fun _ _ _ _ => rfl⟩ k
  rw [Set.image_congr' ofFEmb_id, Set.image_id'] at this
  rwa [Compositum.units, e]

include je jx in
set_option maxHeartbeats 800000 in
theorem exists_tower (two : 2 ≤ frank n) (det : ∀ g ∈ 𝔾, absDet g = 1) (h : Enough 𝓖 V) :
    (∀ t > 0, ∀ᶠ i in late, ∀ s ∈ M.X.tower.pad (fun _ => t) i, ∃ ψ a, M.x (t • ⟨_, h.bell⟩ + include' V ψ) * emb Ω M.X.F a = s) ∧
    ∃ (J : Type) (U : Ultrafilter J) (X : Tower (Op 𝓔.k.lin) M.X.F U Unit (2 * frank n - 2)), X.Above M.X.tower ∧ X.v = M.X.tower.v ∧ X.scalars = M.X.tower.scalars ∧
      (∀ g t s, Tame X t s → Tame X t (UltraPower.map late (M.acts.hom g) s)) ∧
      ∀ {a t ε} {S : Finset V}, 0 < a → Pos t → 0 < ε → (∀ φ ∈ S, φ.1 ∈ degree n a) → ∃ δ > 0, ∀ N A, Narrow 𝓖 C δ N → A.Finite → A ⊆ C.x '' convexHull ℚ S * N →
        ∀ᶠ i in U, excess (Op 𝓔.k.lin) (X.κ i) (tens (j '' A) (X.pad t i)) (od '' X.pad ((fun _ => a) + t) i) ≤ ε := by
  have : NeZero (2 * frank n - 2) := ⟨by omega⟩
  obtain ⟨R, 𝓢, e, f, i, H, rfl, ei, made⟩ := M.made
  obtain rfl : i = (include' V).toAddMonoidHom := AddMonoidHom.ext fun ψ => Subtype.ext (ei ψ)
  obtain ⟨pads, J, U, X, above, v, scalars, moved, terms⟩ := exists_large made (fun ⟨g, t, fin, sub, h⟩ l => ⟨g, t, fin, sub, h.mono fun _ h => h.mono l⟩)
    (Z := Submodule.span ℚ {(⟨_, h.leg⟩ : exponents V), ⟨_, h.leg'⟩}) fun φ m Q q => vol_seg_le (fun P p t => by
      rw [Vol.vol_comap _ _ p, Vol.vol_comap _ _ (p.add ((Lower.isPolytope_cube _).natCast_smul t))]
      refine .trans (congrArg (Grand.Volume.vol _) (funext fun G => ?_)) (Ground.volume_legs 𝓢 e (a := Graph.JointVariety.two n) (fun _ _ => by simp [Graph.JointVariety.two, map_ofNat])
        (p.comp (exponents V).subtype.toAddMonoidHom) t)
      simp only [Lower.cube, Fin.sum_univ_two]; rfl) m q
  refine ⟨fun t p => (pads (fun _ => t) (fun _ => p) 1 one_pos).mono ?_, J, U, X, above, v, scalars, fun g => ?_, fun {a t ε S} p q z deg => ?_⟩
  · rintro i ⟨S, sub, -, N, ⟨g, T, -, poly, -⟩, e⟩
    rw [e]; rintro _ ⟨c, mc, s, ms, rfl⟩
    obtain ⟨_, ⟨θ, m, rfl⟩, rfl⟩ := (M.scalars p.le).le (sub mc)
    obtain ⟨k, -, l⟩ := poly ⟨s, ms, rfl⟩
    obtain rfl := inv_smul_eq_iff.2 l
    obtain ⟨χ, rfl⟩ : ∃ χ, ⟨_, h.bell⟩ + include' V χ = θ := ⟨⟨Periods.ofTheta ⟨θ, m⟩, V.sub_mem θ.2 h.bell⟩, Subtype.ext (add_sub_cancel (bell n) θ.1)⟩
    refine ⟨t • χ + k.1, g⁻¹ • k.2, ?_⟩
    simp only [smul_mul', (M.scalar _).2, map_smul, map_add (include' V), smul_add, M.x.map_add_eq_mul, mul_assoc, LinearMap.toAddMonoidHom_coe]
  · have cancel (g s) : M.acts.hom g⁻¹ (M.acts.hom g s) = s := by rw [← M.acts.mul, inv_mul_cancel, M.acts.one]
    have maps (g : 𝔾) {a} (p : Pos a) : Set.MapsTo (M.acts.hom g) (M.X.tower.scalars a) (M.X.tower.scalars a) := by
      rw [show a = fun _ => a () from rfl, M.scalars (p ()).le]
      rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
      refine ⟨_, ⟨⟨_, stable g v⟩, ⟨m.1.act g.1, by simpa using m.2.1, by rw [Test.integral_act, det g g.2, one_smul, m.2.2]⟩, rfl⟩, ?_⟩
      rw [M.hom_x]; exact congrArg _ (Subtype.ext (map_rat_smul (DistribSMul.toAddMonoidHom _ g.1) _ _).symm)
    exact moved _ ⟨g, rfl⟩ ⟨⟨.id _, M.acts.const g⟩, (M.acts.hom g⁻¹).toRingHom, .id _, M.acts.const _, cancel g⟩ fun a p =>
      (maps g p).image_subset.antisymm fun s m => ⟨_, maps g⁻¹ p m, by simpa using cancel g⁻¹ s⟩
  obtain ⟨δ, pos, terms⟩ := terms (a := fun _ => a) (fun _ => p) q z
  refine (exists_narrow M je jx pos).imp fun η => .imp_right fun k N A thin fin sub => terms _ _ (k N thin) (fin.image _) (Set.image_subset_iff.2 (sub.trans ?_))
  rintro _ ⟨_, ⟨φ, m, rfl⟩, s, ms, rfl⟩
  obtain ⟨_, ⟨θ, theta, rfl⟩, w, mw, eq⟩ := convexHull_min deg (Periods.convex_degree.linear_preimage V.subtype) m
  obtain ⟨χ, mχ, rfl⟩ : ∃ χ ∈ Submodule.span ℚ {(⟨_, h.leg⟩ : exponents V), ⟨_, h.leg'⟩}, (include' V χ).1 = w := by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 mw
    exact ⟨_, Submodule.mem_span_pair.2 ⟨a, b, rfl⟩, by rw [map_add, map_smul, map_smul]; rfl⟩
  have mem : θ ∈ V := (V.smul_mem_iff p.ne').1 ((V.add_mem_iff_left (include' V χ).2).1 (Set.mem_of_eq_of_mem eq φ.2))
  obtain rfl : a • ⟨θ, mem⟩ + include' V χ = φ := Subtype.ext eq
  refine ⟨_, ⟨χ, mχ, rfl⟩, _, ⟨_, (M.scalars p.le).ge ⟨_, ⟨⟨θ, mem⟩, theta, rfl⟩, rfl⟩, _, ⟨s, ms, rfl⟩, rfl⟩, ?_⟩
  simp only [map_mul, jx]; rw [add_comm, M.x.map_add_eq_mul, mul_assoc]; rfl

set_option maxHeartbeats 1600000 in
theorem exists_link (two : 2 ≤ frank n) (lin : 𝔾 ≤ linearGL n) (det : ∀ g ∈ 𝔾, 𝔸.absDet g = 1) (suits : Suits 𝓖 𝔾) (h : Enough 𝓖 V) {H : Type} [Group H]
    [acts : M.X.Acts H] (r : H → 𝔾) (eq : ∀ g, acts.hom g = M.acts.hom (r g))
    (gen : ∀ (C : Cone (Sht.Ground L n) Ω V) (γ : 𝔾 → C.G →ₒ C.G), Periods.Acts 𝓖 C γ → Periods.Generates 𝓖 C fun g => γ (r g)) :
    ∃ T, Nonempty (Link T M.X H (frank n * frank n)) := by
  have := M.countable
  let _ := Variety.algebraAlong ℚ (emb (Sht.Ground L n) Ω)
  obtain ⟨C⟩ := nonempty_cone (Sht.Ground L n) Ω V
  obtain ⟨j, je, jx⟩ := C.out.exists_hom M.cone.isFree
  obtain ⟨γ, act⟩ := exists_acts C lin det suits stable
  obtain ⟨Y, c, pc, vols, J, U, B, ex, own, base, keeps⟩ := exists_flowing 𝓖 C two
  obtain ⟨pads, J', U', X, above, v, scalars, moved, terms⟩ := exists_tower M je jx two det h
  have : Nonempty (C.G →ₒ C.G) := ⟨.id _⟩
  choose! φ flow using fun (k : ℕ) (p : 0 < k) => exists_flow C (c := k) (Nat.cast_pos.2 p)
  have lim {J} {l : Filter J} {N : J → Set C.G} (h : ∀ δ > 0, ∀ᶠ j in l, Narrow 𝓖 C δ (N j)) : Tendsto N l B.narrow :=
    B.tendsto_narrow.2 fun Q q ε p => let ⟨δ, z, k⟩ := keeps Q q ε p; (h δ z).mono fun _ => k _
  let o : V := ⟨_, h.bell⟩
  let T : Total (2 * frank n - 2) := {
    B, narrow := lim own, fine := ⨅ q : ℕ × ℕ, 𝓟 {i | Narrow 𝓖 C (1 / (q.2 + 1)) (φ (q.1 + 1) '' B.base i)}
    le_fine := le_iInf fun q => le_principal_iff.2 (base _ _ (by positivity) (flow _ q.1.succ_pos) _ Nat.one_div_pos_of_nat)
    Θ := C.x.compAddMonoidHom (.mk' (· • o) fun _ _ => add_smul ..), scalar := fun _ => C.out.scalar _, body := body V, convex := convex_body
    base := h.base, polytope := Lower.isPolytope_cube _, nonneg := Lower.cube_nonneg _, volume := h.volume pc vols }
  have fine {k δ} (p : 0 < k) (q : 0 < δ) : ∀ᶠ i in T.fine, Narrow 𝓖 C δ (φ k '' B.base i) := by
    obtain ⟨m, l⟩ := exists_nat_one_div_lt q
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 p
    exact mem_iInf_of_mem (k, m) fun _ h => narrow_mono h l.le
  have mono {k} (p : 0 < k) (t ψ) : φ k (C.x (t • o) * B.x ψ) = C.x ((k : ℚ) • ((t : ℚ) • o + include' V ψ)) := by rw [ex, ← C.x.map_add_eq_mul, (flow k p).2]
  have hull {k : ℕ} {Q t} (m) (p : 0 < k) (q : T.Inside Q) (z : 0 < t) : ∃ S : Finset V, (∀ φ ∈ S, φ.1 ∈ degree n (k * t)) ∧ φ k (T.Θ t) ∈ C.x '' convexHull ℚ S ∧
      ∀ i, Set.MapsTo (φ k) (T.pad Q m t i) (C.x '' convexHull ℚ S * φ k '' B.base i) := by
    have zero (G) := add_nonneg (mul_nonneg (Rat.cast_nonneg.2 z.le) (q.nonneg G)) (mul_nonneg (Nat.cast_nonneg m) (T.nonneg G))
    refine (h.exists_hull q.polytope q.subset m z k).imp fun S => .imp_right fun l => ⟨⟨_, l 0 fun G => (map_zero G).trans_le (zero G),
      (mono p t 0).symm.trans (by simp; rfl)⟩, ?_⟩
    rintro i _ ⟨_, ⟨_, ⟨ψ, x, rfl⟩, s, y, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, l ψ x.2, (mono p t ψ).symm⟩, _, ⟨s, y, rfl⟩, (map_mul (φ k) ..).symm.trans (congrArg _ (mul_assoc ..))⟩
  have total {k : ℕ} {t s} (p : 0 < k) (z : 0 < t) (m : T.IsSection t s) : IsTotal 𝓖 C (k * t) (UltraPower.map late (φ k) (.mk late s)) := by
    obtain ⟨Q, m, f, q, lim, mem⟩ := m
    obtain ⟨S, deg, theta, sub⟩ := hull m p q z
    refine ⟨S, _, deg, (UltraPower.map_mk ..).symm, fun δ pos => (mem.and (lim.eventually (fine p pos))).mono fun i ⟨⟨g, mem⟩, thin⟩ =>
      ⟨_, narrow_insert g thin, image_mem_span (φ k) ((flow k p).const (Nat.cast_pos.2 p)) ?_ mem⟩⟩
    rintro _ (⟨a, m, rfl⟩ | rfl)
    · obtain ⟨_, ⟨ψ, x, rfl⟩, b, y, e⟩ := sub _ m
      exact ⟨_, ⟨ψ, x, ((C.out.scalar ψ).2 g).symm⟩, _, .inr ⟨b, y, rfl⟩, (smul_mul' ..).symm.trans ((congrArg _ e).trans (map_smul (φ k) g a).symm)⟩
    · exact ⟨_, theta, 1, .inl rfl, mul_one _⟩
  have tame {t σ} (p : 0 < t) (m : IsTotal 𝓖 C t σ) : Tame X t (UltraPower.map late j σ) := by
    obtain ⟨S, s, deg, rfl, m⟩ := m
    refine ⟨_, (UltraPower.map_mk ..).symm, fun t' ε q z => ?_⟩
    obtain ⟨δ, pos, k⟩ := terms p q z deg
    refine (m δ pos).mono fun i ⟨N, thin, m⟩ => ?_
    obtain ⟨A, sub, m⟩ := Submodule.mem_span_finite_of_mem_span m
    exact (k N A thin A.finite_toSet sub).mono fun _ => (Variety.excess_le_of_span (Variety.tens_subset_span
      (Set.singleton_subset_iff.2 (image_mem_span j (const_mem M je) (Set.mapsTo_image ..) m)) Submodule.subset_span) Submodule.subset_span).trans
  have comp (k s) : UltraPower.map late (j.comp (φ k)) (.mk late s) = UltraPower.map late j (UltraPower.map late (φ k) (.mk late s)) := by
    simp only [UltraPower.map_mk]; rfl
  refine ⟨T, ⟨{
    large := X, above, v_eq := v, scalars_eq := scalars, into := fun k => j.comp (φ k)
    countable := countable_scalars M, const := fun {k} a p => ?_, scalars := fun {k a c} p q m => ?_, narrow := fun {t} p => (pads t p).mono fun i pad a m => ?_
    terms := fun {k Q} m t p q z t' ε x y => ?_, moved := fun {k t s} g p q m => by rw [eq, comp]; exact moved _ _ _ (tame (by positivity) (total p q m))
    generates := fun {k w t e ε s} p pw pe le big pε m unit => ?_ }⟩⟩
  · obtain ⟨b, e⟩ := (flow k p).const (Nat.cast_pos.2 p) a
    exact Set.mem_of_eq_of_mem (congrArg j e.symm) (const_mem M je b)
  · obtain ⟨_, ⟨θ, mθ, rfl⟩, rfl⟩ := (M.scalars (by positivity)).le m
    obtain ⟨χ, rfl⟩ : ∃ χ, o + include' V χ = θ := ⟨⟨Periods.ofTheta ⟨θ, mθ⟩, V.sub_mem θ.2 h.bell⟩, Subtype.ext (add_sub_cancel (bell n) θ.1)⟩
    exact ⟨χ, mθ, (congrArg j (mono p a (a • χ))).trans (by simp only [jx, map_smul, mul_smul, smul_add])⟩
  · suffices ∀ c : (Op 𝓔.k.lin)ᵐᵒᵖ, ∃ S, Tendsto S atTop B.narrow ∧ ∀ k > 0, ∃ b ∈ Submodule.span (Sht.Ground L n)ᵐᵒᵖ (S k), j (φ k (C.x ((t / k) • o) * b)) = c • a from
      let ⟨S, lim, h⟩ := this 1; fun 𝒩 m => ((eventually_gt_atTop 0).and (lim m)).mono fun k x => ⟨_, x.2, (h k x.1).imp fun _ => .imp_right (·.trans (one_smul ..))⟩
    induction m using Submodule.span_induction with
    | zero => exact fun c => ⟨_, lim fun _ => eventually_narrow 0, fun _ _ => ⟨0, zero_mem _, by simp only [mul_zero, map_zero, smul_zero]⟩⟩
    | smul a s _ i => exact fun c => mul_smul c a s ▸ i _
    | add s s' _ _ i i' =>
      intro c; obtain ⟨S, x, y⟩ := i c; obtain ⟨S', x', y'⟩ := i' c
      refine ⟨_, tendsto_narrow_union B x x', fun k p => ?_⟩
      obtain ⟨b, m, e⟩ := y k p; obtain ⟨b', m', e'⟩ := y' k p
      exact ⟨b + b', (Submodule.span_union ..).ge (Submodule.add_mem_sup m m'), by rw [mul_add, map_add, map_add, e, e', smul_add]⟩
    | mem s m =>
      obtain ⟨ψ, a, rfl⟩ := pad s m
      refine fun c => ⟨_, tendsto_shift B (lim fun _ => eventually_narrow (a * emb _ Ω c.unop)) ψ, fun k p => ⟨_, Submodule.mem_span_singleton_self _, ?_⟩⟩
      have z : (k : ℚ) ≠ 0 := by positivity
      rw [← mul_assoc, map_mul (φ k), mono p, (flow k p).1, flow_cancel (by positivity) (by simp [p.ne']), map_mul j, jx, je, map_mul, M.adjoins.tower,
        map_smul (include' V), smul_add,
        smul_inv_smul₀ z, smul_smul, mul_div_cancel₀ _ z, ← mul_assoc]; rfl
  · obtain ⟨S, deg, -, sub⟩ := hull m p q z
    obtain ⟨δ, pos, l⟩ := terms (by positivity) x y deg
    exact ((fine p pos).filter_mono T.le_fine).mono fun i thin => by
      simpa only [Set.image_image j] using! l _ _ thin (((B.finite_pad ..).image _).image _) (sub i).image_subset
  replace m := total p (by positivity) m
  rw [mul_div_cancel₀ _ (by positivity)] at m
  obtain ⟨g, gen⟩ := gen C γ act pw.le pe le (by simpa [sq] using big) pε (unit.map _) m
  refine ⟨fun i => g (finProdFinEquiv.symm i), fun c m => ?_⟩
  obtain ⟨_, ⟨θ, mθ, rfl⟩, rfl⟩ := (M.scalars (by linarith)).le m
  obtain ⟨τ, b, x, rank, y, near⟩ := gen ((w + t - e) • θ) ⟨θ, mθ, rfl⟩
  have iso := (UltraPower.map late j).rank_map
  have comm (g σ) : UltraPower.map late j (UltraPower.map late (γ (r g)) σ) = UltraPower.map late (acts.hom g) (UltraPower.map late j σ) := by
    obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late σ
    have : j.comp (γ (r g)) = (M.acts.hom (r g)).comp j := C.out.ext (fun a => show j (γ _ _) = M.acts.hom _ (j _) by rw [act.hom_emb, je, je, M.hom_emb])
      fun v => show j (γ _ _) = M.acts.hom _ (j _) by rw [act.hom_x, jx, jx, M.hom_x]
    simp only [UltraPower.map_mk, eq]; exact congrArg _ (funext fun i => DFunLike.congr_fun this (s i))
  refine ⟨_, fun i => UltraPower.map late j (b (finProdFinEquiv.symm i)), tame pe x, rank.trans (iso τ).ge, fun i => tame (pe.trans_le le) (y _), le_of_eq_of_le ?_ ((iso _).trans_le near)⟩
  rw [map_sub, map_sum, ← finProdFinEquiv.symm.sum_comp]
  simp only [map_mul, comm, ← comp, UltraPower.map_diag, jx]

end FormsAsCovers.Blur.Bridge
