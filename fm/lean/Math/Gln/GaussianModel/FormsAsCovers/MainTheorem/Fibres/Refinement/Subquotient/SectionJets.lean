import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.BaseHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.EvenLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.ScalarJets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Products.Lat (unit unit_mem)

local notation "I" => ℕ × ℕ × ℕ

variable {F P : Type} [OpField F] [Divisors P] {d n₀ : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c : Deg H} {s t : Y.Ring} {u v : ℝ × ℝ} {r : ℝ}

variable (M) in
structure Second where
  app (s : Y.Ring) (a b : Deg H) : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b
  add {a b : Deg H} {s t : Y.Ring} : s ∈ Y.all.sec ↑(b - a) → t ∈ Y.all.sec ↑(b - a) → ∀ x, app (s + t) a b x = app s a b x + app t a b x
  comp {a b c : Deg H} {s t : Y.Ring} : s ∈ Y.all.sec ↑(b - a) → t ∈ Y.all.sec ↑(c - b) → ∀ x, app t b c (app s a b x) = app (t * s) a c x
  central {a b : Deg H} (z : Subring.center Y.Ring) : z.1 ∈ Y.all.sec ↑(b - a) → ∀ x, app z a b x = mul M a b z x
  comm {a b e : Deg H} {s t : Y.Ring} : s ∈ Y.all.sec e → t ∈ Y.all.sec ↑(b - a) → ∀ x, app s b (b + e) (mul M a b t x) = mul M _ _ t (app s a (a + e) x)

theorem sec_step {e : Deg H} (m : s ∈ Y.all.sec e) (a) : s ∈ Y.all.sec ↑(a + e - a) := by rwa [add_sub_cancel_left]

def Second.odd (M : Y.Mod H) : Second (spread M) :=
  letI o : Y.Ring →+* Y.Ring := od.compLeft ℕ
  have copy (s) : ∃ g : 𝔖, o s = g • s := (exists_move_on TestsBoundedBy.odd (Set.countable_range s)).imp fun _ e => funext fun n => e _ ⟨n, rfl⟩
  have mem {s D} (m : s ∈ Y.all.sec D) : o s ∈ Y.all.sec D := let ⟨g, e⟩ := copy s; e ▸ Y.hasSwaps.copy g m
  { app s a b := ((ModuleCat.restrictScalars _).map (mul M a b (o s))).hom
    add {a b s t} p q x := show mul M a b _ x = mul M a b _ x + mul M a b _ x by rw [map_add, Over.mul, Tests.Filtration.of_add (mem p) (mem q), map_add]; rfl
    comp p q x := (Over.mul_mul (M := M) (mem p) (mem q) x).trans (by rw [map_mul]; rfl)
    central z m x := let ⟨g, e⟩ := copy z; .trans (by rw [e, smul_center, toEven_central]; rfl) (unspread_mul M m x).symm
    comm {a b e s t} p q x := have up : t ∈ Y.all.sec ↑(b + e - (a + e)) := by rwa [add_sub_add_right_eq_sub]
      (congrArg (mul M b (b + e) (o s)) (unspread_mul M q x)).trans <| (Over.mul_mul (toEven_mem q) (sec_step (mem p) b) _).trans <| .trans
        (by rw [show o s * Y.toEven t = Y.toEven t * o s from funext fun _ => (commute_evenEmbedding_oddEmbedding ..).symm]; rfl)
        ((unspread_mul M up _).trans (Over.mul_mul (sec_step (mem p) a) (toEven_mem up) _)).symm }

theorem exists_second [NeZero d] (Y : X.Over) (H) (pos : 0 < r) : ∃ E : Y.flat.Sheaf H, HasSectionRanks E r ∧ E.IsTidy (CategoryTheory.CategoryStruct.id E.M) ∧ Nonempty (Second E.M) := by
  obtain ⟨V, f, iso, tidy⟩ := Yoneda.exists_tidy (Free.sheaf Y pos H)
  have fair := (hasSectionRanks_sheaf Y pos H).of_iso f iso.iso
  have norm (s) : ‖Y.flat.fn (Y.flat.toEven s)‖ = ‖Y.flat.fn s‖ := by rw [fn_toEven]; exact norm_ev _
  refine ⟨V.spread, ⟨fun c => dim_spread.trans (fair.1 c), fun p q m => ?_⟩, ⟨fun _ _ => ⟨CategoryTheory.CategoryStruct.id _, rfl, rfl⟩, fun c => ?_, fun a ε p => ?_, id⟩, ⟨.odd V.M⟩⟩
  · simpa only [Sheaf.spread_M, reach_spread m, dim_spread, norm] using fair.2 p q (toEven_mem m)
  · exact ⟨V.spread.plain, fun a ε p => ((tidy.steady c).kernels a ε p).mono fun _ => .spread, by simpa using (tidy.steady c).dim⟩
  obtain ⟨δ, z, l⟩ := tidy.thick a ε p
  refine ⟨δ, z, l.mono fun _ h θ o s m le => le_of_eq_of_le ?_ (h θ o _ (toEven_mem m) (le.trans (norm s).ge))⟩
  rw [loss_eq (V.spread.finite _) (V.spread.finite _), loss_eq (V.finite _) (V.finite _), ← reach_spread (by rwa [sub_sub_cancel])]; simp

variable [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {y z : Up F} {φ : X.E n₀}

namespace Second
variable (σ : Second M) (R : T.Trivial L)

variable (L) in
def lim (s : Y.Ring) (a b : Deg H) := (exists_limMap L fun _ => σ.app s a b).choose

theorem lim_lim (x) : σ.lim L s a b (L.lim _ x) = L.lim _ fun q => σ.app s a b (x q) := (exists_limMap L _).choose_spec x

theorem lim_central (x : Subring.center Y.Ring) (m : x.1 ∈ Y.all.sec ↑(b - a)) : σ.lim L x a b = Free.act L a b (Y.steady x) :=
  LinearMap.ext <| L.lim_surjective.forall.2 fun w => by rw [lim_lim]; simp only [σ.central x m]; exact (Free.act_lim L (fun _ => m) (steady_mem m) w).symm

theorem lim_act (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) {e : Deg H} (m : s ∈ Y.all.sec e) {y} (k : y ∈ Y.wideSec ↑(b - a)) (x) :
    σ.lim L s b (b + e) (Free.act L a b y x) = Free.act L _ _ y (σ.lim L s a (a + e) x) := by
  have up (a b : Deg H) : b + e - (a + e) = b - a := add_sub_add_right_eq_sub ..
  have key {a b : Deg H} {t : I → Y.Ring} (p : ∀ q, t q ∈ Y.all.sec ↑(b - a)) (k : Y.seq t ∈ Y.wideSec ↑(b - a)) : ∀ x, σ.lim L s b (b + e) (Free.act L a b (Y.seq t) x) =
      Free.act L _ _ (Y.seq t) (σ.lim L s a (a + e) x) := L.lim_surjective.forall.2 fun x => by
    rw [Free.act_lim L p k, lim_lim, lim_lim, Free.act_lim L (by rwa [up]) (by rwa [up])]; exact congrArg _ (funext fun q => σ.comm m (p q) _)
  let f := σ.lim L s b (b + e) ∘ₗ Free.act L a b y - Free.act L _ _ y ∘ₗ σ.lim L s a (a + e)
  refine sub_eq_zero.1 (eq_zero_of_null (X := ⊤) (f := f) (((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_)
    ENNReal.toReal_nonneg)).resolve_right (Rk.ne_top _ _)) le_rfl (x := x) trivial)
  obtain ⟨⟨δ, δ0, small⟩, τ, den, β, fat, eq⟩ := And.intro (thick a ε pos) (exists_den big k)
  have trim {D t} (h : Y.NearSection₂ H D t) : ∃ r : I → Y.Ring, (∀ q, r q ∈ Y.all.sec (D + δ • H.1)) ∧ Y.seq t = Y.seq r := by
    obtain ⟨θ, l⟩ := Eventually.exists h
    refine ⟨fun q => if θ.1 q ≤ δ then t q else 0, fun q => ?_, mk₃_eq_iff.2 (tendsto_const_nhds.congr' ((θ.2.2.eventually_le_const δ0).mono fun q l => by simp [l]))⟩
    dsimp only; split_ifs with o; exacts [Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right o big.2)) (l q), zero_mem _]
  obtain ⟨⟨τ', p, i⟩, β', q, j⟩ := And.intro (trim den.fat) (trim fat)
  let c := a - δ • Tests.Space.polar H
  have step : a - c = δ • Tests.Space.polar H := sub_sub_cancel ..
  have wide : Y.seq τ' ∈ Y.wideSec ↑(a - c) := by rw [← i, step]; exact wideSec_mono (smul_nonneg δ0.le big.2) (den.fat.mem big .zero)
  rw [zero_add] at p; rw [i, j] at eq
  have low (q) : τ' q ∈ Y.all.sec ↑(a - c) := by rw [step]; exact p q
  refine (ENNReal.toReal_mono (Rk.ne_top _ _) (Rk.anti_right (?_ : (Free.act L c a (Y.seq τ')).range ≤ _))).trans ?_
  · rintro _ ⟨x, rfl⟩
    refine sub_eq_zero.2 (?_ : σ.lim L s b _ (Free.act L a b y _) = Free.act L _ _ y (σ.lim L s a _ _))
    rw [Free.act_act L wide k, key low wide, Free.act_act L (by rwa [up]) (by rwa [up]), eq]
    exact key (by rw [← sub_add_sub_cancel b a c, step]; exact q) (eq ▸ Y.wide.mul_mem_sub wide k) x
  refine (eq_sub_of_add_eq ((Rk.real_add_of_le le_top bot_le (Rk.ne_top _ _)).trans (tendsto_nhds_unique (L.tendsto_dim a) tendsto_const_nhds))).trans_le ?_
  refine le_of_tendsto ((len_seq L low (step ▸ Divisors.smul_mem δ0.le H.2)).const_sub _) ?_
  filter_upwards [small, (tendsto_mk₃ (Y.fn <| τ' ·)).eventually_const_le ((sub_lt_self 1 δ0).trans_eq (isUnit_iff_rank.1 (i ▸ den.unit)).symm)] with q h l
  exact (coker_eq (L.finite 0 a)).ge.trans ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (h δ ⟨δ0, le_rfl⟩ _ (p q) l))

def HasJets (u : ℝ × ℝ) (s : Y.Ring) (z : Up F) : Prop := s ∈ Y.all.sec (T.deg u) ∧ R.Jets u (σ.lim L s) z

variable {σ R}

theorem HasJets.add (h : σ.HasJets R u s y) (k : σ.HasJets R u t z) : σ.HasJets R u (s + t) (y + z) := ⟨add_mem h.1 k.1, (h.2.add k.2).congr fun v _ => by
  rw [map_add]
  exact LinearMap.ext <| L.lim_surjective.forall.2 fun w => by
    rw [Pi.add_apply, Pi.add_apply, LinearMap.add_apply, lim_lim, lim_lim, lim_lim, ← (L.lim _).map_add]
    exact congrArg _ (funext fun _ => (σ.add (sec_step h.1 _) (sec_step k.1 _) _).symm)⟩

theorem HasJets.mul (k : σ.HasJets R v t z) (h : σ.HasJets R u s y) : σ.HasJets R (u + v) (t * s) (z * y) :=
  ⟨by rw [add_comm, map_add]; exact Y.all.mul k.1 h.1, (k.2.mul h.2).congr fun w _ => by
    rw [map_add, map_add, ← add_assoc]
    exact LinearMap.ext <| L.lim_surjective.forall.2 fun w => by
      rw [LinearMap.comp_apply, lim_lim, lim_lim, lim_lim]; exact congrArg _ (funext fun _ => σ.comp (sec_step h.1 _) (sec_step k.1 _) _)⟩

theorem hasJets_central (x : Subring.center Y.Ring) (m : x.1 ∈ Y.all.sec (T.deg u)) : σ.HasJets R u x z ↔ R.Jets u (Free.act L · · (Y.steady x)) z :=
  have e (v) := σ.lim_central (L := L) (a := T.deg v) (b := T.deg (v + u)) x (by rw [map_add]; exact sec_step m _)
  ⟨(·.2.congr fun v _ => e v), (⟨m, ·.congr fun v _ => (e v).symm⟩)⟩

variable [Serves Y.C F] (σ R)

omit [Serves Y.C F] in
theorem hasJets_one (p : 0 ≤ u) : σ.HasJets R u 1 1 := (hasJets_central 1 (Y.all.one (T.nonneg p))).2 (by rw [Subring.coe_one, map_one]; exact R.jets_one p)

theorem exists_jets (p : 0 ≤ u) (m : s ∈ Y.all.sec (T.deg u)) : ∃ z, σ.HasJets R u s z :=
  (R.exists_jets ⟨fun _ => σ.app s, by rintro _ _ _ _ _ _ rfl rfl k -; exact σ.comm m k⟩ p).imp fun _ => .intro m

variable {σ R}

omit [Serves Y.C F] in
theorem HasJets.mono (h : σ.HasJets R u s z) (l : u ≤ v) : σ.HasJets R v s z := by simpa using (σ.hasJets_one R (sub_nonneg.2 l)).mul h

theorem HasJets.zero (p : 0 ≤ u) : σ.HasJets R u 0 0 :=
  let ⟨z, h⟩ := σ.exists_jets R p (zero_mem _); add_eq_left.1 ((add_zero (0 : Y.Ring) ▸ h.add h).2.unique h.2) ▸ h

theorem HasJets.lies (h : σ.HasJets R u s z) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) : Lies T.reserved z := h.2.lies T.off_free le_rfl <| by
  rintro c - a _ rfl x; exact (σ.lim_act big thick h.1 (by simpa using T.emb_mem c) x).symm

theorem HasJets.commutes (h : σ.HasJets R u s z) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (even : T.IsEven L) (U) : (R.plane even).Commutes U u z :=
  h.2.commutes even (h.lies big thick) fun v w y _ m => by rw [map_add, map_add]; exact fun x => (σ.lim_act big thick h.1 (map_sub T.deg w v ▸ m) x).symm

variable (σ R) in
def graph : Subring (Y.Ring × Up F) where
  carrier := {p | ∃ u, σ.HasJets R u p.1 p.2}
  zero_mem' := ⟨0, .zero le_rfl⟩
  one_mem' := ⟨0, σ.hasJets_one R le_rfl⟩
  add_mem' := fun ⟨u, h⟩ ⟨v, k⟩ => ⟨u ⊔ v, (h.mono le_sup_left).add (k.mono le_sup_right)⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩
  neg_mem' {p} := .imp fun u h => by
    obtain ⟨z, k⟩ := σ.exists_jets R h.2.1 (neg_mem h.1)
    rwa [Prod.snd_neg, neg_eq_of_add_eq_zero_right (a := p.2) ((add_neg_cancel p.1 ▸ h.add k).2.unique (HasJets.zero h.2.1).2)]

end Second

theorem NearSectionPair.IsMonomial.exists_factor [Serves Y.C F] {x} (m : T.IsMonomial φ x) {R : T.Trivial L} (h : T.IsEven L) (big : 0 < X.vol (T.deg 1))
    (le : ∀ p, X.val n₀ p φ ≤ (T.deg u).1 p) (j : R.Jets u (Free.act L · · (Y.steady (unit Y φ))) z) : ∃ ν, IsUnit ν ∧ S.IsPoly 0 ν ∧ QuaternionForms.move T.free x * ν = z := by
  obtain ⟨g, e⟩ := exists_move_eq T.free x
  obtain ⟨w, same⟩ : ∃ w : Y.flat.Fnˣ, w.1 = up T.ι (QuaternionForms.move T.free x) := (m.isUnit.map (moveHom T.free)).map (up T.ι)
  have mem : w.1 ∈ Y.wideSec (X.val n₀ · φ) := by rw [same, e, map_smul]; exact smul_mem_wideSec (Divisors.unit_mem (X.unit n₀ φ)) g m.mem
  have off : Lies T.reservedᶜ w.1 := same ▸ (up T.ι).lies_iff.2 (lies_off T.off_free x)
  have fixed : Lies T.reservedᶜ (Y.steady (unit Y φ)) := .of_fixed fun g => by rw [steady_apply, ← seq_smul]; exact congrArg _ (funext fun _ => smul_center ..)
  have far := (lying Y.flat.Fn _).mul_mem (off.of fun g e => w.eq_inv_of_mul_eq_one_left (by rw [← e, ← smul_mul', w.mul_inv, smul_one])) fixed
  have narrow : w⁻¹.1 * Y.steady (unit Y φ) ∈ Y.wideSec (T.deg 0) := wideSec_mono (fun _ => by simp) (Y.wide.mul (inv_mem_wideSec mem) (steady_mem (unit_mem Y (φ := φ) fun _ => le_rfl)))
  obtain ⟨ν, k⟩ : ∃ ν, R.Jets 0 (Free.act L · · (w⁻¹.1 * Y.steady (unit Y φ))) ν := by
    obtain ⟨s, on, eq⟩ := exists_rep (F := Y.Fn) T.off_free.subset_compl_right far
    obtain ⟨r, same, t⟩ := (mem_wideSec (T.isConvex le_rfl)).1 narrow
    rw [← eq] at narrow same ⊢
    refine R.jets_near le_rfl narrow (fun ε p => ((nearby_congr t (mk₃_eq_iff.1 same)).eventually (Y.nearby_cleared (T.isConvex le_rfl) (T.isConvex (v := (ε, ε)) ⟨p.le, p.le⟩) ?_ p)).mono
      fun _ h => by rwa [Set.range_const, map_add]) on
    rw [show (ε, ε) = ε • (1 : ℝ × ℝ) by ext <;> simp, map_smul, Submodule.coe_smul, X.vol_smul (T.isConvex zero_le_one) p.le]; positivity
  obtain ⟨D, l⟩ : ∃ D : ℝ, u ≤ (D, D) := exists_ge_ge u.1 u.2
  have pos : 0 ≤ D := j.1.1.trans l.1
  have wide := steady_mem (unit_mem Y le)
  have one := (Trivial.Jets.standard (D := 0) h k narrow far).raise le_rfl pos
  have two := Trivial.Jets.standard (D := D) (z := z) h (by
    have := ((R.jets_one (sub_nonneg.2 l)).mul j).congr (f' := (Free.act L · · (Y.steady (unit Y φ)))) fun v _ => LinearMap.ext fun y =>
      (Free.act_act L (by rwa [add_sub_cancel_left]) (NearSectionPair.one_mem (by rw [← map_add]; exact T.mono (by simpa))) y).trans (by rw [one_mul])
    rwa [add_sub_cancel, one_mul] at this) (wideSec_mono (T.mono l) wide) fixed
  obtain rfl := one.mul_eq two pos m.mirrored (lies_off T.off_free x) (same ▸ w.mul_inv_cancel_left _)
  exact ⟨ν, isUnit_iff_rank.2 <| (Laurent.rank_le_one _).antisymm <| (isUnit_iff_rank.1 (w⁻¹.isUnit.mul (((IsUnit.of_mul_eq_one (a := unit Y φ) (unit Y (-φ))
    (by simp [← Products.Lat.unit_add])).map (Subring.subtype _)).map Y.steady))).ge.trans (one.le_norm pos), k.poly, rfl⟩

end FormsAsCovers.Summit.Prime.Yoneda
