import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.RegularRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.QuotientSheaf

noncomputable section
namespace FormsAsCovers.Summit.Near.Extension
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Room Tests.Filtration FunctionOperatorPair
open FormsAsCovers.Near.Lift (Semi Acyclic kos)
open Grand.GradedComplexes (filtMod filtMod_act)

theorem isExactAt_filtMod {G B S A R M : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r}
    {𝔸 : Axes 𝒜 r} [Ring A] [Ring R] [AddCommGroup M] [Module R M] [Module A M] [SMulCommClass A R M] {φ : B →+* A} {N : G → Submodule R M} {h g}
    (e : Acyclic 𝔸 φ fun k => (N (g + k • 𝔸.h) : Set M)) : Model.IsExactAt 𝔸 (filtMod 𝒜 φ N h) g := fun v => ⟨fun z => by
  have val v T : (Model.koszul 𝔸 (filtMod 𝒜 φ N h) (g + ·.card • 𝔸.h) v T).1 = kos 𝔸 φ (v · |>.1) T := by
    rw [Model.koszul_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i m => congrArg (Koszul.sign i T • ·)
      (filtMod_act (h := h) (by rw [← Finset.card_erase_add_one m, succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact 𝔸.mem i) _)
  obtain ⟨b, m, e⟩ := e (v · |>.1) (v · |>.2) (funext fun T => (val v T).symm.trans congr(($z T).1))
  exact ⟨fun T => ⟨b T, m T⟩, funext fun T => Subtype.ext ((val ..).trans (congrFun e T))⟩, by rintro ⟨v, rfl⟩; exact Model.koszul_koszul v⟩

theorem exists_coordinates {C : Type} [OpField C] {V : Submodule Cᵐᵒᵖ (ℕ → C)} {k} (s : Grand.Lift.Seen V (.range k)) :
    ∃ ι : ModuleCat.of Cᵐᵒᵖ V →ₗ[Cᵐᵒᵖ] Fin k → C, Rk ι.ker ⊥ = 0 ∧ ∀ (c : C) (v w : V), w.1 = c • v.1 → ι w = c • ι v :=
  ⟨.funLeft _ _ Fin.val ∘ₗ V.subtype, (congrArg (Rk · ⊥) (LinearMap.ker_eq_bot'.2 fun v z =>
    Subtype.ext (s _ v.2 fun i n => congrFun z ⟨i, Finset.mem_range.1 n⟩))).trans (Rk.self _), fun _ _ _ => congrArg (· ∘ Fin.val)⟩

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {D : P → ℝ} {𝕊 : Room Y} (Z : Extension 𝕊) (big : X.IsBig H)
  (N N' : 𝕊.Source H) {a b : Deg H} {s : Z.model.Ring} {ξ : ℕ → Z.model.C}

abbrev of (m : s ∈ Z.model.all.sec D) : Z.model.C := Z.hom ⟨s, mem_ring m⟩

def value : Z.model.all.Alg H →+* Z.model.C := Z.hom.comp <| Z.model.all.value.codRestrict _ <| DirectSum.Decomposition.inductionOn (Z.model.all.deg H)
  (by rw [map_zero]; exact zero_mem _) (fun x => mem_ring (value_mem x.2)) fun _ _ p q => by rw [map_add]; exact add_mem p q

def row (a : Deg H) : Submodule Z.model.Cᵐᵒᵖ (ℕ → Z.model.C) :=
  ⨅ (g : Nef H) (s : Z.ring) (_ : s.1 ∈ Z.model.all.sec ↑(g.1 - a)), (up N g).comap (times (Z.hom s))

variable {Z N N'}

theorem mem_row : ξ ∈ Z.row N a ↔ ∀ (g : Nef H) (s : Z.ring), s.1 ∈ Z.model.all.sec ↑(g.1 - a) → Z.hom s • ξ ∈ up N g := by
  simp only [row, Submodule.mem_iInf]; rfl

theorem smul_mem_row (m : s ∈ Z.model.all.sec ↑(b - a)) (h : ξ ∈ Z.row N a) : Z.of m • ξ ∈ Z.row N b := mem_row.2 fun g t n => by
  rw [smul_smul, ← map_mul]; exact mem_row.1 h g _ (mul_mem_sub _ m n)

theorem isUnit_of (m : s ∈ Z.model.all.sec D) (u : IsUnit s) : IsUnit (Z.of m) := isUnit_iff_rank.2 ((norm_eq _).trans (isUnit_iff_rank.1 (u.map Z.model.fn)))

theorem commute_center (t : Subring.center Z.model.Ring) (m) (s) : Commute (Z.hom s) (Z.hom ⟨t, m⟩) :=
  Commute.map (Subtype.ext (Subring.mem_center_iff.1 t.2 s)) Z.hom

theorem commute_of {x : 𝕊.L} (o : Lies (.range TestsBoundedBy.odd) x) (c : ∀ a, Commute x (𝕊.σ a)) (m : s ∈ Z.model.all.sec D) : Commute (twice _ x) (Z.of m) := by
  have ratio {y u : Z.model.C} (i : IsUnit u) (p : Commute (twice _ x) u) (q : Commute (twice _ x) (y * u)) : Commute (twice _ x) y := by
    obtain ⟨u, rfl⟩ := i; simpa only [Units.mul_inv_cancel_right] using q.mul_right p.units_inv_right
  have slow {Q z} (h : Z.IsSlow Q z) : Commute (twice _ x) (Z.limit z).2 := Commute.map (x := fun _ => x) (y := (snd <| z ·)) (Pi.commute_iff.2 fun q =>
    Submodule.span_induction (p := fun z _ => Commute x (snd z)) (by rintro _ ⟨a, -, rfl⟩; exact (congrArg _ (𝕊.act_fn _)).mpr (c _)) (.zero_right _)
      (fun _ _ _ _ => .add_right) (fun k _ _ h => h.mul_right (o.apart (lies_ev k.unop) disjoint_halves.symm).commute) ((h q.1).choose_spec.2 q.2)) mk₂
  have terms {Q : ∀ n, Val (X.E n) → ℝ} (q : ∀ n, IsPolytope (Q n)) (s : Z.ring) (m : ∀ n, s.1 n ∈ (Z.model.variety n).𝒜 (Q n)) : Commute (twice _ x) (Z.hom s) :=
    let ⟨_, _, a, b, _, u, e⟩ := exists_slow q m; ratio u (slow b) ((congrArg _ e).mpr (slow a))
  obtain rfl | ⟨U, Q, q, -, k⟩ := id m
  · exact (congrArg _ (map_zero Z.hom)).mpr (.zero_right _)
  obtain ⟨R, r⟩ := X.exists_near X.isConvex_first
  obtain ⟨τ, a, b, u⟩ := Z.model.exists_terms q r X.vol_first ((Tests.Tower.mem_sec q).2 k)
  lift τ to Z.ring using let ⟨_, _, _, _, m, _⟩ := exists_slow r.polytope a; m
  exact ratio (isUnit_iff_rank.2 ((norm_eq τ).trans (isUnit_iff_rank.1 u))) (terms r.polytope τ a) (by rw [← map_mul]; exact terms (q.add r).polytope _ b)

variable (Z N)

theorem exists_embedding (a) : ∃ (g : _) (u : Z.model.C), IsUnit u ∧ Z.row N a ≤ (up N g).map (times u) := by
  obtain ⟨n, c⟩ := (frame Y H).absorbs a
  obtain ⟨z, m, u⟩ := Z.model.exists_central (nsmul_mem H.2 n)
  obtain ⟨u, e⟩ := isUnit_of m u
  exact ⟨⟨_, c⟩, ↑u⁻¹, Units.isUnit _, fun ξ k => ⟨u.1 • ξ, e ▸ mem_row.1 k _ _ (by rw [add_sub_cancel_left]; exact m), inv_smul_smul u ξ⟩⟩

theorem fg_row (a) : (Z.row N a).FG := let ⟨g, _, _, l⟩ := Z.exists_embedding N a
  inf_of_le_right l ▸ Saturated.fg_inf (.iInf fun g => .iInf fun _ => .iInf fun _ => (saturated_up N g).comap _) ((fg_up N g).map _)

include big

theorem row_eq (g : Nef H) : Z.row N g = up N g := le_antisymm (fun _ m => by simpa using mem_row.1 m g 1 (one_mem_sub ..))
  fun _ m => mem_row.2 fun _ s k => smul_mem_up big N s k (add_sub_cancel ..).le m

theorem acyclic (g : Nef H) : Acyclic (Z.model.all.axes H) Z.value fun k => (up N (g + k • (frame Y H).h) : Set (ℕ → Z.model.C)) := by
  obtain ⟨x, c, e⟩ := exists_chart_eq Z.model H
  replace e i : Z.value ((Z.model.all.axes H).x i) = Z.of (Z.model.mem_of_isChart c i) := congrArg Z.hom (Subtype.ext (e i))
  exact (congrArg (IsExact (up N) · (frame Y H).h) (funext e)).mpr (Z.isExact N big (h := (frame Y H).h) c) g

theorem mem_up_of_scalars (k : ℕ) {g : Nef H}
    (h : ∀ (t : Subring.center Z.model.Ring) (m : t.1 ∈ Z.model.all.sec (k • H.1)), Z.of m • ξ ∈ up N (g + k • (frame Y H).h)) : ξ ∈ up N g := by
  induction k generalizing g ξ with
  | zero =>
    have := h 1 (Z.model.all.one (zero_smul ..).ge)
    rwa [show Z.of _ = 1 from map_one Z.hom, one_smul, zero_smul, add_zero] at this
  | succ k ih =>
    obtain ⟨x, c, e⟩ := exists_chart_eq Z.model H
    replace e i : Z.value ((Z.model.all.axes H).x i) = Z.of (Z.model.mem_of_isChart c i) := congrArg Z.hom (Subtype.ext (e i))
    obtain ⟨b, m, eq⟩ := Z.acyclic big N g (kos (Z.model.all.axes H) Z.value fun T => if T = ∅ then ξ else 0) (fun T => Submodule.sum_mem _ fun i m => zsmul_mem (by
      dsimp only; split; swap; simp
      rw [← Finset.card_erase_add_one m, ‹T.erase i = ∅›, e]
      refine ih fun t n => ?_
      rw [smul_smul, ← map_mul, add_assoc, ← add_smul, add_comm _ k]
      exact h (t * x i) (succ_nsmul H.1 k ▸ Z.model.all.mul n (Z.model.mem_of_isChart c i))) _) (FormsAsCovers.Near.Lift.kos_kos _)
    replace eq i : Z.of (Z.model.mem_of_isChart c i) • b ∅ = Z.of (Z.model.mem_of_isChart c i) • ξ := by
      simpa [FormsAsCovers.Near.Lift.kos_apply, Koszul.sign, e] using congrFun eq {i}
    obtain ⟨z, n, u⟩ := Z.model.exists_central (nsmul_mem H.2 (d + 1))
    obtain ⟨w, p, sum⟩ := exists_sum_chart c (Model.Near.zero (X := X)).convex (Z.model.sec_le (zero_add _).ge n)
    have : Z.of n = ∑ i, Z.of (p i) * Z.of (Z.model.mem_of_isChart c i) := by
      simp only [(commute_center (x _) ..).eq]; simp only [← map_mul, ← map_sum]; exact congrArg Z.hom (Subtype.ext (by simpa using sum.symm))
    have : b ∅ = ξ := (isUnit_of n u).smul_bijective.1 (by simp only [this, Finset.sum_smul, mul_smul, eq])
    simpa [this] using m ∅

omit big

def module : Z.model.Mod H := filtMod _ Z.value (Z.row N) fun _ _ _ m _ => smul_mem_row (value_mem m)

theorem coe_act {x} (m : x ∈ Z.model.all.deg H (b - a)) (v : (Z.module N).obj a) : ((Z.module N).act a b x v).1 = Z.value x • v.1 := filtMod_act m v

theorem coe_mul (m : s ∈ Z.model.all.sec ↑(b - a)) (v : (Z.module N).obj a) : (Model.Over.mul (Z.module N) a b s v).1 = Z.of m • v.1 :=
  (Z.coe_act N (of_mem ..) v).trans (congrArg (Z.hom · • v.1) (Subtype.ext (value_of m)))

theorem isTorsionFree : IsTorsionFree (Z.module N) := fun _ _ _ m u v w e =>
  Subtype.ext ((isUnit_of m u).smul_bijective.1 ((Z.coe_mul N m v).symm.trans ((congrArg Subtype.val e).trans (Z.coe_mul N m w))))

theorem isPlain : Model.Over.IsPlain (Z.module N) := ⟨fun a => saturated_bot_pi.isLat_of_fg (Z.fg_row N a), fun a => by
  obtain ⟨g, u, unit, l⟩ := Z.exists_embedding N a
  obtain ⟨k, s⟩ := sees N g
  refine ⟨k, (exists_coordinates (V := Z.row N a) fun v m z => ?_).imp fun ι h => ⟨h.1, fun c v => h.2 _ _ _
    ((Z.coe_mul N (Model.Over.const_mem_sub c a) v).trans (congrArg (· • v.1) (hom_const c _)))⟩⟩
  obtain ⟨ξ, p, rfl⟩ := l m
  obtain rfl := s.seen ξ p fun i n => unit.mul_right_eq_zero.1 (z i n)
  exact map_zero _⟩

include big

theorem isExactAt (c : IsConvex a.1) : Model.IsExactAt (Z.model.all.axes H) (Z.module N) a := by
  have e (k : ℕ) : (Z.row N (a + k • (Z.model.all.axes H).h) : Set (ℕ → Z.model.C)) = (up N (⟨a, c⟩ + k • (frame Y H).h) : Set (ℕ → Z.model.C)) := by
    rw [← Z.row_eq big, AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, show (Z.model.all.axes H).h = (convex P).polar H from rfl,
      show (frame Y H).h.1 = (convex P).polar H from rfl]
  have h := (congrArg (Acyclic (Z.model.all.axes H) Z.value) (funext e)).mpr (Z.acyclic big N ⟨a, c⟩)
  have := isExactAt_filtMod (N := Z.row N) (h := fun _ _ _ m _ => smul_mem_row (value_mem m)) h
  exact this

theorem isRegular : Model.Over.IsRegular (Z.module N) := fun g c => by
  simpa only [zero_smul, add_zero] using (Model.good_iff_exact (g := g)).2 (fun n => Z.isExactAt big N ((convex P).Convex.add_mem c (nsmul_mem H.2 n))) 0

def sheaf : Z.model.Sheaf H := ⟨Z.module N, Z.isPlain N, Z.isRegular big N,
  (Z.isRegular big N).thick (fun a => ((Z.isPlain N).isOver a).finite) fun _ p => ⟨1, one_pos, ((Z.isTorsionFree N).kernels _ _).mono p.le⟩⟩

theorem size_sheaf (c : IsConvex a.1) : (Z.sheaf big N).size a = N.chi a := .trans (congrArg ENNReal.toReal ((Rk.top_bot_subtype (Z.row N a)).trans
  ((congrArg (Rk · ⊥) (Z.row_eq big N ⟨a, c⟩)).trans (sees N _).choose_spec.rank))) (N.rank ⟨a, c⟩)

theorem hilbert_sheaf [NeZero d] : (Z.sheaf big N).hilbert = N.chi := Model.polyFun_ext fun _ c => ((Z.sheaf big N).hilbert_eq c).trans (Z.size_sheaf big N c)

variable {N}

omit big in
theorem map_up (x : 𝕊.L) (V) : (along (twice 𝕊.L)).up (.map (times x) V) = ((along (twice 𝕊.L)).up V).map (times (twice _ x)) :=
  Semi.up_map _ (fun _ => funext fun _ => map_mul (twice 𝕊.L) ..) V

def map (f : FormsAsCovers.Near.Lift.Arrow (𝕊.ambient H)) : Z.module f.src ⟶ Z.module f.tgt :=
  have comm {D s} (m : s ∈ Z.model.all.sec D) (ξ : ℕ → Z.model.C) : twice _ f.x • Z.of m • ξ = Z.of m • twice _ f.x • ξ :=
    funext fun _ => (commute_of (f.lies.mono 𝕊.thick.subset) f.comm m).left_comm _
  GrMod.homMk (fun a => ModuleCat.ofHom ((times (twice _ f.x)).restrict (p := Z.row f.src a) (q := Z.row f.tgt a) fun ξ m => mem_row.2 fun g s n =>
    Semi.up_mono _ (Submodule.map_le_iff_le_comap.2 (f.maps g)) ((map_up f.x _).ge ⟨_, mem_row.1 m g s n, comm n ξ⟩)))
    fun _ _ _ m => ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <|
      (congrArg (twice _ f.x • ·) (Z.coe_act _ m v)).trans ((comm (value_mem m) v.1).trans (Z.coe_act f.tgt m ⟨twice _ f.x • v.1, _⟩).symm)

theorem Rk_map (f : FormsAsCovers.Near.Lift.Arrow (𝕊.ambient H)) (g : Nef H) : Rk ((Z.map f).app g).hom.range ⊥ = Rk ((f.src.sec g).map (times f.x)) ⊥ := by
  rw [← ((sees f.tgt g).choose_spec.mono (Submodule.map_le_iff_le_comap (f := times f.x).2 (f.maps g))).rank, map_up, ← up, ← Z.row_eq big]
  refine (Rk.map_eq (f := (Z.row f.tgt g).subtype) Subtype.val_injective ..).symm.trans (congrArg₂ (Rk · ·) (le_antisymm ?_ ?_) (Submodule.map_bot _))
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v.1, v.2, rfl⟩
  · rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨⟨v, m⟩, rfl⟩, rfl⟩

variable (le : ∀ g, N'.sec g ≤ N.sec g)

def incl : (Z.sheaf big N').M ⟶ (Z.sheaf big N).M := Z.map ⟨N', N, 1, lies_one, fun _ => .one_left _, fun g ξ m => (one_smul 𝕊.L ξ).symm ▸ le g m⟩

theorem coe_incl (v) : ((Z.incl big le).app a v).1 = v.1 := (congrArg (· • v.1) (map_one (twice 𝕊.L))).trans (one_smul ..)

theorem injective_incl (a) : Function.Injective ((Z.incl big le).app a) := fun v w e => Subtype.ext ((Z.coe_incl big le v).symm.trans (e ▸ Z.coe_incl big le w))

abbrev cone : Z.model.Sheaf H := quot (Z.incl big le) (Z.injective_incl big le)

theorem hilbert_cone [NeZero d] : (Z.cone big le).hilbert = N.chi - N'.chi := by rw [hilbert_quot, hilbert_sheaf, hilbert_sheaf]

theorem thin_cone {v : Deg H} (p : IsConvex a.1) (q : IsConvex v.1) :
    Model.Over.thin (Z.cone big le).M a v ≤ (N.chi (a + v) - N.chi a) + (N'.chi (a + v) - N'.chi a) := by
  simpa only [size_sheaf _ _ _ p, size_sheaf (a := a + v) _ _ _ (Divisors.add_mem p q)] using
    thin_quot (a := a) _ (Z.injective_incl big le) (Z.isTorsionFree N) q

theorem kills_cone (h : ∀ g g' : Nef H, g.1.1 + D ≤ g'.1.1 → N.sec g ≤ N'.sec g') : Model.Over.Kills (Z.cone big le).M D := fun a b l => by
  by_cases m : 1 ∈ Z.model.all.sec ↑(b - a); swap
  · exact (congrArg _ (dite_eq_right m)).trans (map_zero _)
  refine ModuleCat.hom_ext (Submodule.quot_hom_ext _ _ _ fun v => (app_act (toQuotient (Z.incl big le)) a b _ v).symm.trans
    ((Submodule.Quotient.mk_eq_zero _).2 ⟨⟨v.1, mem_row.2 fun g s n => ?_⟩, Subtype.ext ((Z.coe_incl big le _).trans
      ((Z.coe_mul N m v).trans ((congrArg (· • v.1) (map_one Z.hom)).trans (one_smul ..))).symm)⟩))
  obtain ⟨k, p, q⟩ := (((frame Y H).eventually_nef a).and ((frame Y H).eventually_nef b)).exists
  refine Z.mem_up_of_scalars big N' k fun t m => ?_
  rw [smul_smul, ← commute_center t, mul_smul]
  exact smul_mem_up (g := ⟨_, q⟩) (g' := g + k • (frame Y H).h) big N' s n (le_of_eq (show b.1 + k • H.1 + (g.1.1 - b.1) = g.1.1 + k • H.1 by abel))
    (Semi.up_mono _ (h ⟨_, p⟩ _ ((add_right_comm ..).trans_le (add_le_add l le_rfl))) (mem_row.1 v.2 _ _ (by rw [add_sub_cancel_left]; exact m)))

end FormsAsCovers.Summit.Near.Extension
