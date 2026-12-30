import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Thickness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.InverseImage
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Koszul

noncomputable section
namespace FormsAsCovers.Summit
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Finset Tests.Sec

variable {P P' P'' : Type} [Divisors P] [Divisors P'] [Divisors P''] {d d' d'' : ℕ} {pull : (P → ℝ) → P' → ℝ} {X : Model P d} {X' : Model P' d'} {H : (Summit.convex P).Convex}
  {H' : (Summit.convex P').Convex} {u v : P → ℝ}

namespace IsPull

@[simps] def linear (h : IsPull pull) : (P → ℝ) →ₗ[ℝ] P' → ℝ where
  toFun := pull
  map_add' _ _ := funext fun p => by obtain ⟨_, e⟩ | e := h.apply p <;> simp [e]
  map_smul' _ _ := funext fun p => by obtain ⟨_, e⟩ | e := h.apply p <;> simp [e]

variable (h : IsPull pull)
include h

theorem monotone : Monotone pull := fun _ _ l p => by obtain ⟨_, e⟩ | e := h.apply p <;> simp [e, l _]

theorem mem_deg (dom : pull H.1 ∈ Deg H') (m : u ∈ Deg H) : pull u ∈ Deg H' := by
  obtain ⟨c, a, b⟩ := m
  obtain ⟨e, -, k⟩ := (Deg H').smul_mem c dom
  have x : h.linear (c • H.1 + u) ∈ (Summit.convex P').Convex := h.convex a
  have y : h.linear (c • H.1 - u) ∈ (Summit.convex P').Convex := h.convex b
  rw [h.linear.map_add, h.linear.map_smul] at x; rw [h.linear.map_sub, h.linear.map_smul] at y
  have l v : h.linear v = pull v := rfl
  exact ⟨e, by simpa [← add_assoc, l] using add_mem k x, by simpa [l] using add_mem k y⟩

protected def deg (dom : pull H.1 ∈ Deg H') : Deg H →ₗ[ℝ] Deg H' := h.linear.restrict (p := Deg H) (q := Deg H') fun u m => h.mem_deg (u := u) dom m

@[simp] theorem coe_deg (dom : pull H.1 ∈ Deg H') (g) : (h.deg dom g).1 = pull g := rfl

end IsPull

namespace Model

section
open Tests Tests.Tower
variable {K : Type} [OpField K] {T : Tower K d P} {T' : Tower K d' P'} {f : ∀ n, T.E n →+ T'.E n} (map : ∀ n, (T.X n).Hom (T'.X n).toPads (f n))
  (near : ∀ {D Q}, T.Near D Q → T'.Near (pull D) fun n G => Q n (G.comp (f n)))

def pullRing : T.Ring →+* T'.Ring := RingHom.pi fun n => (UltraPower.map late (map n).hom).toRingHom.comp (Pi.evalRingHom _ n)

omit [Divisors P] [Divisors P']
include near

theorem pullRing_mem (narrow : ∃ (h : ℕ → P → ℝ) (N : ℕ → T.Deg), Antitone N ∧ (∀ j, T.Near (h j) (N j) ∧ 0 ≤ N j ∧ 0 < T.vol (h j)) ∧
    ∀ D Q, T'.Near D Q → Tendsto (fun j => T'.vol (pull (h j) + D)) atTop (𝓝 (T'.vol D))) (mono : Monotone pull) {s} (m : s ∈ T.sec u) : pullRing map s ∈ T'.sec (pull u) := by
  obtain rfl | ⟨U, Q, q, le, m⟩ := m
  · exact .inl (map_zero _)
  refine .inr ⟨_, _, near q, mono le, ?_⟩
  obtain ⟨H, N, anti, good, lim⟩ := narrow
  obtain ⟨J, top, frac⟩ := exists_slow (F := fun n j => ∃ (σ : (T.X n).Limˣ) (c : UltraPower K late), σ.1 ∈ (T.X n).𝒜 (N j n) ∧ ‖c‖ ≤ (2 ^ j)⁻¹ ∧
      s n * (σ - emb _ _ c) ∈ (T.X n).𝒜 (Q n + N j n)) (fun n => ⟨1, 1, one_mem_𝒜 ((good 0).2.1 n), by simp⟩) fun j => by
    filter_upwards [(ENNReal.Tendsto.const_mul (a := 2 ^ j) (m (good j).1).comap (by simp)).eventually_lt
      (ENNReal.tendsto_ofReal (T.tendsto (good j).1)) (by simpa using (good j).2.2)] with n k
    exact exists_const_fraction ((good j).2.1 n) (by rwa [Rk_Γ])
  have thin : T'.IsNarrow fun n G => N (J n) n (G.comp (f n)) := fun U R r => ENNReal.tendsto_nhds_zero.2 fun ε p => by
    obtain ⟨j, l⟩ := ((ENNReal.tendsto_ofReal ((lim _ _ r).sub_const (T'.vol U))).eventually_lt_const (u := ε) (by simpa)).exists
    filter_upwards [top.eventually_ge_atTop j,
      (tendsto_Rk (T'.add (near (good j).1) r) r fun n _ => le_add_of_nonneg_left ((good j).2.1 n _)).eventually_le_const l] with n k l
    exact le_trans (Rk.mono_left ((T'.X n).Γ_mono fun G => (add_comm ..).trans_le (add_le_add (anti k n _) le_rfl))) l
  refine thin.maps_of_fraction (near q) top fun n => ?_
  obtain ⟨σ, c, a, small, b⟩ := frac n
  replace b := (map n).mem b
  rw [map_mul, map_sub, map_emb_const] at b
  obtain ⟨τ, e⟩ := σ.isUnit.map (UltraPower.map late (map n).hom)
  refine ⟨τ, c, ?_⟩
  rw [e]; exact ⟨(map n).mem a, small, b⟩

theorem exists_sum_pull {L} {x : ∀ n, Fin (d + 1) → Cen (T.X n)} (l : T.Near u L) (k : ∀ n, IsParams _ (L n) (x n)) {D Q} (q : T'.Near D Q) {s}
    (m : s ∈ T'.sec (D + (d + 1) • pull u)) : ∃ b : _ → T'.Ring, (∀ i, b i ∈ T'.sec (D + d • pull u)) ∧ ∑ i, pullRing map (x · i) * b i = s := by
  replace near (j : ℕ) := T'.add q (near_nsmul (near l) j)
  refine (solve (β := Unit) (g := fun _ i => pullRing map (x · i)) (a := fun _ => s) (fun V R r => ?_) (fun _ => near d) ?_).imp
    fun _ h => ⟨h.1, h.2 ()⟩
  · refine ((mem_sec (near _)).1 m r).comap.right fun n ξ m => ?_
    obtain ⟨b, o, z⟩ := (k n).pull (map n) (T.polytope l n) (T'.polytope (T'.add q r) n) 0 le_rfl (fun T => if T = univ then s n • ξ else 0) (fun T => by
      split; exacts [(T'.X n).Γ_mono (le_of_eq (by simp only [*, card_fin, zero_add]; exact add_right_comm ..)) m, zero_mem _])
      fun T => sum_eq_zero fun i _ => by simp [show T.erase i ≠ univ from fun e => notMem_erase i T (e ▸ mem_univ i)]
    refine ⟨fun i => Koszul.sign i univ • b (univ.erase i), fun i => zsmul_mem ((T'.X n).Γ_mono (le_of_eq ?_) (o _)) _, fun _ => ?_⟩
    · simp only [card_erase_of_mem (mem_univ i), card_fin, zero_add]; exact add_right_comm ..
    · have := sub_eq_zero.1 (z univ)
      simp only [ite_true] at this
      exact .trans (sum_congr rfl fun i _ => smul_comm ..) (by first | exact this | exact this.symm)
  · choose b q using fun n => (k n).exists_one (T.polytope l n)
    refine ⟨fun i => pullRing map (b · i) * s, fun _ => ?_⟩
    simp only [← mul_assoc, ← map_mul, ← sum_mul, ← map_sum]
    rw [show ∑ i, (fun n => (x n i).1) * (b · i) = (1 : T.Ring) from funext fun n => (Finset.sum_apply ..).trans (q n), map_one, one_mul]

end

variable (X) in
def Hom.refl : X.Hom X id := ⟨⟨fun p => .inl ⟨p, fun _ => rfl⟩, id⟩, .id .., fun _ => .id _, fun n => ⟨fun _ => rfl, (X.chart n).axioms.narrow.congr fun _ => (Set.image_id _).symm⟩,
  fun _ _ => rfl, 1, one_pos, by simp⟩

theorem Hom.polytope_val (f : X.Hom X' pull) {n Q} (q : IsPolytope Q) (p) : Q ((X'.val n p).comp (f.exp n)) = pull (Q ∘ X.val n) p := by
  obtain ⟨x, e⟩ | e := f.isPull.apply p <;> rw [e]
  · exact congrArg Q (AddMonoidHom.ext fun φ => (congrFun (f.val n φ) p).trans (e _))
  · exact (congrArg Q (AddMonoidHom.ext fun φ => (congrFun (f.val n φ) p).trans (e _))).trans (show Q 0 = 0 by simpa using q.map_smul le_rfl 0)

theorem Hom.near_pull (f : X.Hom X' pull) {Q} (h : X.Near u Q) : X'.Near (pull u) fun n G => Q n (G.comp (f.exp n)) := by
  obtain ⟨C, z, l⟩ := f.weak
  refine ⟨f.isPull.convex h.1, fun n => (h.2 n).comp _, fun ε q => (h.3 _ (div_pos q z)).mono fun n k p => ?_⟩
  specialize l p
  obtain ⟨x, e⟩ | e := f.isPull.apply p <;> simp only [f.polytope_val (h.2 n), e] at l ⊢
  · exact (k x).trans (by grw [l, ← mul_assoc, div_mul_cancel₀ _ z.ne'])
  · simpa using (mul_pos q (X'.weak_pos p)).le

variable {K F F' : Type} [OpField K] [Algebra ℚ K] [OpField F] [Consts K F] [HasPoints K F] [OpField F'] [Consts K F'] [HasPoints K F']

structure Hom.Extends (f : X.Hom X' pull) (c : Change X.k X.F K F) (c' : Change X'.k X'.F K F') where
  hom : F →ₒ F'
  const (a : K) : hom (emb K F a) = emb K F' a
  comm (s : X.F) : hom (c.hom s) = c'.hom (f.change.hom s)

def Hom.same (f : X.Hom X' pull) (Y : X'.Over) : f.Extends (f.under Y).change Y.change := ⟨.id _, fun _ => rfl, fun _ => rfl⟩

namespace Hom.Extends
variable {f : X.Hom X' pull} {c : Change X.k X.F K F} {c' : Change X'.k X'.F K F'} (e : f.Extends c c')

local notation "𝐘" => Over.mk (X := X) K F c
local notation "𝐙" => Over.mk (X := X') K F' c'

def ring : 𝐘.Ring →+* 𝐙.Ring := (UltraPower.map late e.hom).toRingHom.compLeft ℕ

def pads (n : ℕ) : (𝐘.variety n).Hom (𝐙.variety n).toPads (f.exp n) := ⟨e.hom, e.const, fun φ => (e.comm _).trans (congrArg c'.hom ((f.maps n).x φ)), fun m =>
  ((f.maps n).map c').mem <| Powers.BaseChange.mem (j := .id K) (X := (𝐘.variety n).toPads) (Y := ((X.chart n).map (f.change.trans c')).variety.toPads)
    ⟨e.hom, e.const, fun _ => e.comm _, rfl, rfl, fun D i => ((X.chart n).pad_map (K := X.k) _ D i).trans (.trans (by simp only [Set.image_image, e.comm]; rfl)
      (congrArg (e.hom '' ·) ((X.chart n).pad_map (K := X.k) (K' := K) c.hom D i)).symm), (Change.same e.hom e.const).excess⟩ (𝐘.variety n).axioms m⟩

theorem ring_const (a) : e.ring (𝐘.const a) = 𝐙.const a := funext fun n => map_emb_const (e.pads 0) (a n)

theorem mem_sec {s} (m : s ∈ 𝐘.all.sec u) : e.ring s ∈ 𝐙.all.sec (pull u) := by
  obtain ⟨N, near, pos⟩ : ∃ N, X.Near X.first N ∧ ∀ n G, 0 ≤ N n G :=
    let ⟨_, h⟩ := X.exists_near X.isConvex_first; ⟨_, sup_of_le_left X.first_nonneg ▸ h.sup .zero, fun _ _ => le_sup_right⟩
  obtain ⟨t, anti, z, lim⟩ := (0 : ℝ).exists_seq_rat_strictAnti_tendsto
  exact pullRing_mem (T := 𝐘.tower) (T' := 𝐙.tower) e.pads f.near_pull ⟨fun j => (t j : ℝ) • X.first, fun j n => (t j : ℝ) • N n,
    fun _ _ l n G => mul_le_mul_of_nonneg_right (Rat.cast_le.2 (anti.antitone l)) (pos n G),
    fun j => ⟨near.smul (t := fun _ => t j) (fun _ => mod_cast (z j).le) tendsto_const_nhds, fun n G => mul_nonneg (z j).le (pos n G), (X.isBig_first.smul (z j)).pos⟩,
    fun D _ r => ((X'.tendsto_vol (f.isPull.convex near.1) r.1).comp (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall z⟩)).congr
      fun j => congrArg (X'.vol <| · + D) (f.isPull.linear.map_smul (t j : ℝ) X.first).symm⟩ f.isPull.monotone m

theorem central (x : Subring.center 𝐘.Ring) : e.ring x ∈ Subring.center _ := Subring.mem_center_iff.2 fun _ => funext fun n =>
  (Apart.commute (.of_fixed fun g => (map_smul (UltraPower.map late e.hom) g (x.1 n)).symm.trans (congrArg _ (congrFun (𝐘.hasSwaps.fix g x) n)))).symm

theorem exists_sum {x} (h : 𝐘.all.IsChart u x) {D} (cv : IsConvex D) {s} (m : s ∈ 𝐙.all.sec (D + (d + 1) • pull u)) :
    ∃ b : _ → 𝐙.Ring, (∀ i, b i ∈ 𝐙.all.sec (D + d • pull u)) ∧ ∑ i, e.ring (x i) * b i = s := by
  obtain ⟨⟨L, x, l, k, rfl⟩, Q, q⟩ := And.intro h (X'.exists_near cv)
  exact exists_sum_pull (T := 𝐘.tower) (T' := 𝐙.tower) e.pads f.near_pull l k q m

variable (dom : pull H.1 ∈ Deg H')

abbrev map : 𝐘.all.Map 𝐙.all H H' := ⟨f.isPull.deg dom, e.ring, e.mem_sec⟩

theorem isProper : (e.map dom).IsProper := by
  obtain ⟨⟨x, h, m, -⟩, n, l⟩ := And.intro (𝐘.all.params H.2) (Tests.Space.eventually_convex (-((d + 1) • ⟨_, dom⟩ : Deg H'))).exists
  refine ⟨e.central, n, x, m, fun s k => (e.exists_sum h l (𝐙.sec_le (neg_add_cancel_right ..).ge k)).imp fun b ⟨o, q⟩ =>
    ⟨fun i => 𝐙.sec_le (le_of_eq ?_) (o i), .trans (sum_congr rfl fun i _ => Subring.mem_center_iff.1 (e.central _) _) q⟩⟩
  change n • H'.1 + -((d + 1) • pull H.1) + _ = n • H'.1 - pull H.1; module

open Model.Over in
def push (E : 𝐙.Sheaf H') : 𝐘.Sheaf H :=
  have reg : Over.IsRegular (Y := 𝐘) ((e.map dom).res E.M) := fun _ => (e.isProper dom).good fun _ c => E.regular _ (f.isPull.convex c)
  ⟨(e.map dom).res E.M, ⟨fun _ => E.plain.space _, fun a => (E.plain.isOver (f.isPull.deg dom a)).imp fun _ => .imp fun ι h => ⟨h.1, fun k v =>
    congr(ι ($((e.map dom).res_act E.M (const_mem_sub k a)) v)).trans (.trans (congrArg (fun s => ι (mul E.M _ _ s v)) (e.ring_const k)) (h.2 k v))⟩⟩, reg,
    reg.thick (fun _ => E.finite _) fun ε p => (eventually_mem_nhdsWithin.and (E.eventually_kernels (a := f.isPull.deg dom ((convex P).polar H))
      (v := f.isPull.deg dom ((convex P).polar H)) (f.isPull.convex H.2) (f.isPull.convex H.2) p)).exists.imp fun θ h => ⟨h.1, fun s m u => by
        have := h.2
        rw [← map_smul, Kernels, ← map_add] at this
        rw [Model.reach, (e.map dom).res_act E.M (by rwa [add_sub_cancel_left])]
        exact this _ (e.mem_sec m) (u.map _)⟩⟩

variable (E : (Over.mk (X := X') K F' c').Sheaf H')

theorem size_push (g) : (e.push dom E).size g = E.size (f.isPull.deg dom g) := rfl

theorem mul_push {a b : Deg H} {s} (m : s ∈ 𝐘.all.sec ↑(b - a)) :
    Over.mul (e.push dom E).M a b s = Over.mul E.M (f.isPull.deg dom a) (f.isPull.deg dom b) (e.ring s) := (e.map dom).res_act E.M m

theorem thin_push (a v) : Over.thin (e.push dom E).M a v ≤ Over.thin E.M (f.isPull.deg dom a) (f.isPull.deg dom v) := Real.iSup_le (fun s =>
  le_trans (by rw [Over.loss, e.mul_push dom E (by simpa using s.2.1), ← map_add]; rfl)
    (Over.loss_le_thin (E.finite _) (E.finite _) (e.mem_sec s.2.1) (s.2.2.map e.ring))) (Over.thin_nonneg ..)

theorem kills_push (p : 0 ≤ u) (h : Over.Kills E.M (pull u)) : Over.Kills (e.push dom E).M u := fun a b l => by
  rw [e.mul_push dom E (𝐘.all.one (p.trans (le_sub_iff_add_le'.2 l))), map_one]
  exact h _ _ ((f.isPull.linear.map_add a u).ge.trans (f.isPull.monotone l))

end Hom.Extends

theorem polyFun_ext {p q : PolyFun (Deg H)} (h : ∀ g : Deg H, IsConvex g.1 → p g = q g) : p = q := by
  suffices ∀ (n : ℕ) (f : Deg H → ℝ), (fwdDiff ((convex P).polar H))^[n] f = 0 → (∀ g : Deg H, IsConvex g.1 → f g = 0) → f = 0 from
    let ⟨n, z⟩ := (p - q).exists_iterate ((convex P).polar H)
    PolyFun.ext fun g => sub_eq_zero.1 (congrFun (this n _ z fun g c => sub_eq_zero.2 (h g c)) g)
  intro n; induction n with intro f z k
  | zero => exact z
  | succ n ih =>
    have e := ih _ z fun g c => by rw [fwdDiff, k g c, k (g + (convex P).polar H) (Divisors.add_mem c H.2), sub_self]
    exact funext fun g => let ⟨m, c⟩ := (Tests.Space.eventually_convex g).exists
      (Function.Periodic.nsmul (fun g => sub_eq_zero.1 (congrFun e g)) m g).symm.trans (k _ (add_comm g _ ▸ c))

theorem Hom.Extends.hilbert_push [NeZero d] [NeZero d'] {f : X.Hom X' pull} {c : Change X.k X.F K F} {c' : Change X'.k X'.F K F'} (e : f.Extends c c')
    (dom : pull H.1 ∈ Deg H') (E g) : (e.push dom E).hilbert g = E.hilbert (f.isPull.deg dom g) :=
  DFunLike.congr_fun (polyFun_ext (q := .mk (E.hilbert <| f.isPull.deg dom ·) fun b => (E.hilbert.exists_iterate (f.isPull.deg dom b)).imp fun n z => funext fun g => by
      simpa only [fwdDiff_iter_eq_sum_shift, map_add, map_nsmul, Pi.zero_apply] using congrFun z (f.isPull.deg dom g))
    fun g c => ((e.push dom E).hilbert_eq c).trans (E.hilbert_eq (g := f.isPull.deg dom g) (f.isPull.convex c)).symm) g

def Over.again (Y : X.Over) : (Hom.refl X).Extends Y.change Y.change := ⟨.id _, fun _ => rfl, fun _ => rfl⟩

end Model
end FormsAsCovers.Summit
