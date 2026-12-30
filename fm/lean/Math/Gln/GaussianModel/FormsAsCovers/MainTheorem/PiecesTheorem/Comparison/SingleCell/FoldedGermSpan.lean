import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.DensityMeasure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.SubquotientRounding

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda
open Grand.Limit (Divisors IsConvex)
open Free (act)
open NearSectionPair (Preserves push pushMat)
open Model.Over (Flat steady_mem)
open FormsAsCovers.Summit.Prime (many)
variable {P F Ω C ι κ : Type} [OpField F] [OpField Ω] [OpField C] [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {J : Site ↪ Site}
  {a b h o : Deg H} {r ε δ : ℝ} {n t : ℕ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω} {W : Plane S φ T.reserved}
  {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {j : C →+* Up W.E} {U : Set Site}
  {V V' : GradedSubmodules (moved (J.trans T.free) L)} {Z Z' : Sites.Sub W R j} (c : IsConvex h.1)
variable {c}

theorem relLength_iSup_map_matrixUnits {M ι : Type} [AddCommGroup M] [Module Cᵐᵒᵖ M] [Module.Finite Cᵐᵒᵖ M] [Fintype ι] [DecidableEq ι] {e : ι → ι → M →ₗ[Cᵐᵒᵖ] M} {w} {X K : Submodule Cᵐᵒᵖ M}
    (mul : ∀ i j x, e w i (e j w x) = if i = j then e w w x else 0) (keeps : ∀ i j, K ≤ K.comap (e i j)) (fix : ∀ x ∈ X, x - e w w x ∈ K) :
    xs (⨆ i, X.map (e i w)) K = Fintype.card ι * xs X K := by
  let f : (ι → M) →ₗ[_] M := ∑ i, e i w ∘ₗ .proj i
  have image : ⨆ i, X.map (e i w) = (Submodule.pi .univ fun _ => X).map f := by
    simp only [← Submodule.iSup_map_single, Submodule.map_iSup, ← Submodule.map_comp]
    exact iSup_congr fun i => congrArg (X.map ·) (LinearMap.ext fun x => by simp [f, Pi.single_apply, apply_ite])
  have same : (Submodule.pi .univ fun _ => X) ⊓ K.comap f = (Submodule.pi .univ fun _ => X) ⊓ .pi .univ fun _ => K := Submodule.ext fun x => and_congr_right fun m =>
    ⟨fun k i _ => (K.sub_mem_iff_left (by simpa [f, mul] using keeps w i k)).1 (fix _ (m i trivial)), fun k => by simpa [f] using K.sum_mem (t := .univ) fun i _ => keeps i w (k i trivial)⟩
  have inf (A B : Submodule Cᵐᵒᵖ (ι → M)) : xs A B = xs A (A ⊓ B) := by
    have e (B) : Rk A B = Rk ⊤ (B.comap A.subtype) := by rw [← Rk.map_left, Submodule.map_subtype_top]
    exact congrArg ENNReal.toReal ((e _).trans (.trans (by simp) (e _).symm))
  rw [image, relLength_map_left, inf, same, ← inf, relLength_pi₂]; simp

omit [NeZero d] in
theorem rank_copies {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Cᵐᵒᵖ)} (_ : ∀ a, Module.Finite Cᵐᵒᵖ (M.obj a))
    (K K' X V : Generic.Part M) (e : ∀ a, ι → ι → M.obj a →ₗ[Cᵐᵒᵖ] M.obj a) (w : ι) (p : α → Deg H) (q : β → Deg H) {x} (mem : ∀ i j, x i j ∈ Y.all.deg H (q j - p i))
    (comm : ∀ r s i v, (M.act (p r) (q s) (x r s)).hom (e _ i w v) = e _ i w ((M.act (p r) (q s) (x r s)).hom v))
    (mul : ∀ a i j v, e a w i (e a j w v) = if i = j then e a w w v else 0) (keeps : ∀ a i j, K.row a ≤ (K.row a).comap (e a i j)) (fix : ∀ r, ∀ v ∈ X.row (p r), v - e _ w w v ∈ K.row _)
    (rows : ∀ a, V.row a = K.row a ⊔ ⨆ i, (X.row a).map (e a i w)) (same : ∀ r, K'.row (q r) = K.row _) :
    Fintype.card ι * Rk (Generic.matrix (X.mod K') p q x).range ⊥ = Rk (Generic.matrix (V.mod K) p q x).range ⊥ := by
  classical
  rw [Prime.rank_mod _ _ _ _ mem, Prime.rank_mod _ _ _ _ mem]
  have swap (i) : Generic.matrix M p q x ∘ₗ .piMap (fun r => e (p r) i w) = .piMap (fun r => e (q r) i w) ∘ₗ Generic.matrix M p q x :=
    LinearMap.ext fun v => funext fun r => by simp [Generic.matrix, comm]
  have low : (Submodule.pi .univ fun r => K.row (p r)).map (Generic.matrix M p q x) ≤ .pi .univ fun r => K.row (q r) := Submodule.map_le_iff_le_comap.2 fun v m r _ => by
    simpa [Generic.matrix] using (K.row (q r)).sum_mem (t := .univ) fun i _ => K.keeps (mem i r) (m i trivial)
  generalize Generic.matrix M p q x = Φ at swap low
  have key := relLength_iSup_map_matrixUnits (e := fun i j => .piMap fun r => e (q r) i j) (w := w) (X := (Submodule.pi .univ fun r => X.row (p r)).map Φ) (K := .pi .univ fun r => K.row (q r))
    (fun i j v => funext fun r => (mul ..).trans (by split <;> rfl)) (fun i j v m r _ => keeps _ i j (m r trivial)) (by
      rintro _ ⟨v, m, rfl⟩
      exact low ⟨v - LinearMap.piMap (fun r => e (p r) w w) v, fun r _ => fix r _ (m r trivial), (map_sub ..).trans (congrArg _ congr($(swap w) v))⟩)
  have pi : (Submodule.pi .univ fun r => V.row (p r)) = (.pi .univ fun r => K.row (p r)) ⊔ ⨆ i, (Submodule.pi .univ fun r => X.row (p r)).map (.piMap fun r => e (p r) i w) := by
    simp only [rows, ← Submodule.iSup_map_single, Submodule.map_iSup, Submodule.map_sup, iSup_sup_eq, ← Submodule.map_comp]
    refine congrArg _ (iSup_comm.trans (iSup_congr fun i => iSup_congr fun r => congrArg₂ _ (LinearMap.ext fun v => funext fun t => ?_) rfl))
    exact (Pi.apply_single (fun r => e (p r) i w) (fun _ => map_zero _) r v t).symm
  simp only [← Submodule.map_comp, ← swap] at key
  rw [pi, ← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (Rk.ne_top _ _)) (Rk.ne_top _ _), ENNReal.toReal_mul, ENNReal.toReal_natCast]
  simp only [same, Submodule.map_sup, Submodule.map_iSup, ← Submodule.map_comp]
  exact key.symm.trans ((relLength_eq_mass_sup_sub ..).trans (.trans (by rw [sup_right_comm, sup_eq_right.2 low, sup_comm]) (relLength_eq_mass_sup_sub ..).symm))

variable (T) in
def fixedSec : Y.flat.C →+* Y.flat.Fn := (emb _ Y.flat.Fn).toRingHom.comp (moveHom T.free)

variable (W R) in
abbrev hullOf (U : Set Site) (p : IsConvex a.1) (q : IsConvex b.1) (X : Sites.Space W k a) : Sites.Space W k b :=
  ⨆ t : {t : ℕ × ℕ × ℕ → Y.Ring // Prime.Joins a b t ∧ Lies Uᶜ t}, X.map (Mx.lin (Sites.step W R p q t))

def Unfolds {x : Fin (k a) → Op A.L} (g : Sites.Germ W R x) (U : Set Site) (n : ℕ) (X : Sites.Space W k a) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (w : ι) (c : ι → ι → Y.flat.C) (s : ι → ℕ × ℕ × ℕ → Y.Ring), Fintype.card ι = n ∧ FormsAsCovers.Hall.IsUnits c ∧ (∀ i j, Lies U (c i j)) ∧
    (∀ i, (∀ q, s i q ∈ Y.all.sec 0) ∧ Y.seq (QuaternionForms.move T.free (s i)) = fixedSec T (c i w)) ∧ (∀ v, ∀ ξ ∈ g.𝒵 v, act L _ _ (fixedSec T (c w w)) (ξ ()) = ξ ()) ∧
      X = ⨆ i, (Mx.img (Matrix.replicateCol Unit (g.z ·.2))).map (Mx.lin (Sites.step W R g.row g.row (s i)))

omit [NeZero d] in
theorem lies_seq {s : ℕ × ℕ × ℕ → Y.Ring} (l : Lies U s) : Lies U (Y.seq s) := l.of fun g e => by rw [← seq_smul, e]

omit [NeZero d] in
theorem step_comm (p : IsConvex a.1) (q : IsConvex b.1) (cv : IsConvex (b - a).1) {s t : ℕ × ℕ × ℕ → Y.Ring} (x : ∀ q, s q ∈ Y.all.sec 0) (y : Prime.Joins a b t)
    (e : Commute (Y.seq (QuaternionForms.move T.free s)) (Y.seq (QuaternionForms.move T.free t))) : Sites.step W R q q s * Sites.step W R p q t = Sites.step W R p q t * Sites.step W R p p s := by
  have f (a : Deg H) := T.fresh_move (a := a + o) (b := a + o) Set.countable_empty (s := s) (by simpa using x) (by simpa using! IsConvex.zero) (by simpa using Nominal.lies _)
  have g := T.fresh_move (a := a + o) (b := b + o) Set.countable_empty (s := t) (by simpa using y.3) (by simpa using cv) (by simpa using Nominal.lies _)
  have := congrArg W.lift ((NearSectionPair.sec_mul (R a p).1 (R b q).1 (R b q).1 g.free (f b).free ((f b).mul g).free rfl).trans
    (NearSectionPair.sec_mul (R a p).1 (R a p).1 (R b q).1 (f a).free g.free ((f b).mul g).free (by simpa only [map_mul] using e.eq)).symm)
  simp only [Plane.lift, Matrix.map_mul] at this
  exact Matrix.ext fun r c => by simpa only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_unique] using! congrFun₂ this r.2 c.2

set_option maxHeartbeats 1600000 in
theorem exists_unfolded (holds : Sites.Holds W R j) (pencils : W.HasPencils) (ample : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o)) (fit : IsFit L T) (start : IsConvex o.1)
    {x : Fin (k a) → Op A.L} (g : Sites.Germ W R x) : ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, ∀ (count : U.Countable) ⦃n X⦄, Unfolds g U n X → ∀ ⦃J : Site ↪ Site⦄, .range J ⊆ Uᶜ →
    ∀ {near Z ρ} {Q : Subquotient L (J.trans T.free) near}, Q.N = g.span count → Q.K = T.generic ⊥ → Q.IsTrue a o T Z ρ → ∃ V ≥ torsion J L T,
      (∀ t : ℕ, IsInside (t • h - a) → ∀ ε > 0, W.Nears (fun _ => (R _ (many c t)).1.1) (Sites.family T L (t • h) o V.1) (hullOf W R U g.row (many c t) X) ε) ∧
      ∀ ⦃l η ω w b⦄ (D : Strong.Rounded Y l η ω), (∀ e ∈ Generic.window (Strong.bare Y H) l (Generic.reach d), e + b ∈ Q.good) → Mirrors D w (part Q.upper) (part Q.lower) b →
        ∃ D' : Strong.Rounded Y l (n * η) (n * ω ·), D'.chi = (n : ℝ) • D.chi ∧ Mirrors D' w (part V) (part (torsion J L T)) b := by
  refine (Sites.nears_span (p := g.row) holds pencils ample g.stable g.same).imp fun U₀ => .imp_right ?_
  rintro nears U le count _ _ ⟨ι, _, _, w, u, s, rfl, units, on, seq, fix, rfl⟩ J off near Z ρ Q span tors isTrue
  have wide (x) (a : Deg H) : fixedSec T x ∈ Y.wideSec ↑(a - a) := by simpa using! NearSectionPair.emb_mem (T := T) (moveHom T.free x)
  have apart (i j) {y : Y.flat.Fn} (l : Lies (T.free '' Uᶜ) y) : Commute (fixedSec T (u i j)) y :=
    (((emb _ Y.flat.Fn).lies_iff.2 (lies_move T.free (on i j))).apart l ((Set.disjoint_image_iff T.free.injective).2 disjoint_compl_right)).commute
  have lies {a b s} (f : (T.room count).Fresh a b s) : Lies (T.free '' Uᶜ) (Y.seq s) := lies_seq (compl_compl (T.free '' Uᶜ) ▸ f.lies :)
  obtain ⟨e, defn⟩ : ∃ e : ∀ a, ι → ι → L.mod.obj a →ₗ[Y.flat.Cᵐᵒᵖ] L.mod.obj a, ∀ a i j, e a i j = act L a a (fixedSec T (u i j)) := ⟨_, fun _ _ _ => rfl⟩
  have comm {a b : Deg H} {s} (m : s ∈ Y.all.sec ↑(b - a)) (i j x) : act L a b (left Y (J.trans T.free) s) (e a i j x) = e b i j (act L a b (left Y (J.trans T.free) s) x) := by
    rw [defn, defn, Free.act_act L (wide ..) (Q.wide (Q.mem m)), Free.act_act L (Q.wide (Q.mem m)) (wide ..),
      (apart i j ((lies_left ..).mono (by rintro _ ⟨t, rfl⟩; exact ⟨J t, off ⟨t, rfl⟩, rfl⟩) : Lies _ (left Y (J.trans T.free) s))).eq]
  have zero (a : Deg H) (v) : act L a a 0 v = 0 := left_eq_add.1 ((congrArg (act L a a · v) (add_zero 0).symm).trans (FibreRefinement.act_add (L := L) (zero_mem _) (zero_mem _) _))
  have keeps (a i j) : T.generic ⊥ a ≤ (T.generic (L := L) ⊥ a).comap (e a i j) := defn .. ▸ (preserves_torsion (wide _ a)).2 rfl
  replace fix (a) : g.span count a ≤ (T.generic ⊥ a).comap (act L a a (fixedSec T (1 - u w w))) := closure_le ((saturated_closure _).comap _) <| iSup_le fun V =>
    Submodule.map_le_iff_le_comap.1 <| NearSectionPair.Small.le <| .of V.2 fun _ => by
      rw [NearSectionPair.swell_map (wide ..), relLength_map_left]
      refine relLength_mono₂ le_rfl (closure_le (saturated_bot.comap _) (iSup_le fun p => Submodule.map_le_iff_le_comap.2 fun ξ m => ?_))
      have f := p.2.2.wide
      change act L _ _ _ (act L _ _ _ (ξ ())) = 0
      rw [← fix _ ξ m, Free.act_act L (wide ..) f, ← (apart w w (lies p.2.2)).eq, ← Free.act_act L f (wide ..), Free.act_act L (wide ..) (wide ..), ← map_mul, sub_mul, units.mul, if_pos rfl,
        one_mul, sub_self, map_zero]
      exact zero ..
  let V := subs (L := L) (J := J.trans T.free) (fun a => ⨆ i, (Q.gen a).map (e a i w)) fun a b s m => iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun x k =>
    Submodule.mem_iSup_of_mem (p := fun i => (Q.gen b).map (e b i w)) i ⟨_, Q.gen_le (Q.mem m) k, (comm m ..).symm⟩
  have : Nonempty ι := ⟨w⟩
  refine ⟨torsion J L T ⊔ V, le_sup_left, fun t inside ε pos => ?_, fun l η ω v b D good same => ?_⟩
  · have f (i) := T.fresh_move (a := t • h + o) (b := t • h + o) Set.countable_empty (s := s i) (by simpa using (seq i).1) (by simpa using! IsConvex.zero) (by simpa using Nominal.lies _)
    obtain ⟨𝒵, Z, same, close, lim⟩ := Plane.Nears.sum (s := .univ) fun i _ => (nears U le count (many c t) inside.above (g.span count)
      ⟨NearSectionPair.le_generic ((T.room count).preserves_scalar g.𝒵), le_rfl⟩ (ε / 2 / Fintype.card ι) (by positivity)).map (fun _ : Unit => (R _ (many c t)).1.1) fun _ _ => (f i).free.maps E.M
    rw [Finset.card_univ, mul_div_cancel₀ _ (by positivity)] at close lim
    rw [family_sup, ← bot_sup_eq (hullOf ..), ← add_halves ε]
    refine (nears_torsion (c := c) fit start (half_pos pos)).sup ⟨𝒵, Z, same, ?_, lim.mono fun n l => ?_⟩
    · convert close using 1
      simp only [hullOf, Finset.sup_univ_eq_iSup, Submodule.map_iSup, ← Submodule.map_comp, ← Mx.lin_mul, ← NearSectionPair.Room.column_eq _ (fun _ : Unit => (R _ (many c t)).1) fun _ => f _]
      exact iSup_comm.trans (iSup_congr fun i => iSup_congr fun y => by
        rw [← step_comm g.row (many c t) inside.isConvex (seq i).1 y.2.1 ((seq i).2 ▸ apart i w
          (lies (T.fresh_move (a := a) (b := t • h) count y.2.1.3 inside.isConvex y.2.2)))])
    convert l using 1
    have eq := (Q.gen_eq (add_right_comm (t • h) _ o ▸ isTrue.good (sub_add_eq_add_sub (t • h) a _ ▸ inside.add (T.isConvex (v := ((n : ℝ), (n : ℝ)) + 1) (by constructor <;> dsimp <;> positivity))))).trans (congrFun span _)
    have equiv {a} (N : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)) : N.comap (.proj ()) = N.map (LinearMap.pi fun _ : Unit => .id) :=
      le_antisymm (fun x m => ⟨_, m, rfl⟩) (Submodule.map_le_iff_le_comap.2 fun _ => id)
    simp only [Finset.sup_univ_eq_iSup, iSup_apply, Sites.family, V, subs, eq, equiv, Submodule.map_iSup, ← Submodule.map_comp]
    exact iSup_congr fun i => by
      refine congrArg₂ _ (LinearMap.ext fun x => funext fun _ => .symm ?_) rfl
      rw [LinearMap.comp_apply, NearSectionPair.push_apply, Fintype.sum_unique, (f i).lim, (seq i).2, defn]; rfl
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  refine ⟨{ D with c := Fintype.card ι * D.c, pos := mul_pos (by positivity) D.pos, under := by simpa [mul_div_mul_left _ _ n0] using D.under,
                   reads := by simpa [mul_div_mul_left _ _ n0] using D.reads }, mul_smul (Fintype.card ι : ℝ) .., fun α β _ _ p q x mem => ?_⟩
  dsimp only
  rw [ENNReal.coe_mul, mul_assoc, same p q x mem, mul_left_comm]; refine congrArg _ ?_
  replace mem (i j) : x i j ∈ Y.all.deg H (q j + b - (p i + b)) := by simpa using mem i j
  rw [Transport.Frame.gauge_eq, Transport.Frame.gauge_eq]
  refine rank_copies (M := moved (J.trans T.free) L) (fun a => inferInstanceAs (Module.Finite _ (L.mod.obj a))) (part (torsion J L T)) (part Q.lower) (part Q.upper)
    (part (torsion J L T ⊔ V)) e w (p · + b) (q · + b) mem (fun r s i v => ?_) (fun a i j v => ?_) keeps (fun r (v : L.mod.obj _) m => ?_) (fun _ => rfl)
      fun r => (Q.tors_eq (Q.round (good _ (q r).2))).trans (congrFun tors _)
  · obtain ⟨y, sec, eq⟩ := Tests.Filtration.exists_of (mem r s)
    rw [← eq, moved_act _ L sec (add_sub_cancel ..)]; exact comm sec i w v
  · rw [defn, defn, defn]
    refine (Free.act_act L (wide ..) (wide ..) v).trans ?_
    rw [← map_mul, units.mul]; split; rfl
    rw [map_zero]; exact zero ..
  have := fix _ (((Q.gen_eq (good _ (p r).2)).trans (congrFun span _)).le m)
  rwa [Submodule.mem_comap, map_sub, eq_sub_of_add_eq ((FibreRefinement.act_add (L := L) (sub_mem (wide 1 _) (wide (u w w) _)) (wide (u w w) _) v).symm.trans
    (congrArg (act L _ _ · _) (sub_add_cancel ..))), map_one, Free.act_one, ← defn] at this

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
