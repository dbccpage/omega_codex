import Gln.GaussianModel.Varieties.Jets.ShortExact
import Gln.GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.ExactUpToTorsion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety RamanujanBound.Stable Finset Function CategoryTheory TensorProduct

theorem stable_of_sum {A M N ι : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Fintype ι] (u : ι → M →ₗ[A] N) (v : ι → N →ₗ[A] M)
    {z} (h : ∀ m, ∑ i, v i (u i m) = m) (s : z ∈ stable A N) : z ∈ stable A M :=
  have ⟨r, q⟩ := s
  mem_stable (F := ι → N →₀ A) (.pi (r ∘ₗ u ·)) (∑ i, v i ∘ₗ Finsupp.linearCombination A id ∘ₗ .proj i) fun m => by simp [q, ← smul_sum, h]

variable {k σ : Type} [CommRing k] {X Y Z : Variety k} {S T : Blocks} (e : Embedded X S) {e' : Embedded Y T} {E F H K : X.Mod} {z w : X.A}

def pushIso (f : Map Y X) (f' : Map Z X) (N : Y.Mod) (N' : Z.Mod) (u : N →+ N') (smul : ∀ a n, u (f.ring a • n) = f'.ring a • u n)
    (bij : ∀ g, Set.BijOn u (N.deg (f.deg g)) (N'.deg (f'.deg g))) : f.push N ≅ f'.push N' :=
  f'.isoPushOf N' _ ⟨⟨fun m => u (f.fromPush N m), by simp⟩, by simp [smul]⟩ fun g => (bij g).comp (f.bijOn_fromPush N g)

theorem finite_push [IsNoetherianRing Y.A] (f : Map Y X) (inj : Injective f.deg) (onto : ∀ g, ∀ b ∈ Y.deg (f.deg g), ∃ a, f.ring a = b) (N : Y.Mod)
    [Module.Finite Y.A N] : Module.Finite X.A (f.push N) := by
  classical
  obtain ⟨s, sub, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Submodule.span Y.A {n | ∃ g, n ∈ N.deg (f.deg g)}))
  choose d hd using fun n : s => sub n.2
  refine ⟨Submodule.fg_def.2 ⟨.range fun n => f.toPush N (d n) ⟨n, hd n⟩, Set.finite_range _,
    Submodule.eq_top_iff'.2 ((f.push N).induction (fun g m h => ?_) fun _ _ => add_mem)⟩⟩
  obtain ⟨c, q⟩ := Submodule.mem_span_finset'.1 (span.le (Submodule.subset_span ⟨g, f.fromPush_mem h⟩))
  choose a ha using fun n => onto (g - d n) _ (Y.O.proj_mem _ (c n))
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, f.fromPush_injective N inj ?_⟩
  rw [← N.proj_of_mem (f.fromPush_mem h), ← q, map_sum, map_sum]
  exact sum_congr rfl fun n _ => by rw [LinearMap.map_smulₛₗ, ha, f.fromPush_toPush, N.proj_smul_right (hd n), map_sub]

theorem exists_snd (e : Embedded X S) (g b) (h : b ∈ (X.prod Y).deg ((X.snd Y).deg g)) : ∃ a, (X.snd Y).ring a = b := by
  refine prod_induction (C := (· ∈ (X.snd Y).ring.range)) h (fun a m y _ => ?_) fun _ _ => Subring.add_mem _
  obtain ⟨c, rfl⟩ : a ∈ (algebraMap k X.A).range := e.unit_induction (C := fun v a => v = 0 → a ∈ (algebraMap k X.A).range) (v := 0) (fun c _ => ⟨c, rfl⟩)
    (fun _ _ => zero_mem _) (fun _ _ _ a b h => add_mem (a h) (b h)) (fun _ i _ _ _ _ h => by simpa using congrFun h i) (e.unit_nought ▸ m) rfl
  exact ⟨c • y, show (1 ⊗ₜ (c • y) : X.A ⊗[k] Y.A) = _ by rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩

def aboveMap (f : E ⟶ F) : e.above E 0 →ₗ[X.A] e.above F 0 := f.hom.restrict fun _ h =>
  (Mod.spanDeg_le (S := (e.above F 0).comap f.hom)).2 (fun _ c _ m => e.mem_above (f.map_mem m) c) h

def Stab (z : X.A) (E : X.Mod) : Prop := z ∈ stable X.A (e.above E 0)

variable {e}

theorem mem_above {g m} (h : m ∈ E.deg g) (c : g ∈ e.cone) : m ∈ e.above E 0 := e.mem_above h (by simpa)

theorem Stab.of_sum {ι : Type} [Fintype ι] (s : Stab e z F) (u : ι → (E ⟶ F)) (v : ι → (F ⟶ E)) (h : ∀ m, ∑ i, v i (u i m) = m) : Stab e z E :=
  stable_of_sum (aboveMap e <| u ·) (aboveMap e <| v ·) (fun m => Subtype.ext ((Submodule.coe_sum ..).trans (h m))) s

theorem Stab.of_iso (s : Stab e z F) (i : E ≅ F) : Stab e z E := s.of_sum (fun _ : Unit => i.hom) (fun _ => i.inv) (by simp)

theorem stab_push (f : Map Y X) (inj : Injective f.deg) (N : Y.Mod) {ι : Type} [Fintype ι] (φ : ι → N →+ X.A) (v : ι → N)
    (lin : ∀ i a n, φ i (f.ring a • n) = a * φ i n) {h : ι → X.G} (c : ∀ i, h i ∈ e.cone) (mem : ∀ i, v i ∈ N.deg (f.deg (h i)))
    (sum : ∀ g ∈ e.cone, ∀ n ∈ N.deg (f.deg g), ∑ i, f.ring (φ i n) • v i = f.ring z • n) : Stab e z (f.push N) := by
  let u : f.push N →ₗ[X.A] ι → X.A := .pi fun i => ⟨⟨fun m => φ i (f.fromPush N m), by simp⟩, by simp [lin]⟩
  let w := Fintype.linearCombination X.A fun i => (⟨_, mem_above (f.toPush_mem N ⟨_, mem i⟩) (c i)⟩ : e.above (f.push N) 0)
  have : e.above (f.push N) 0 ≤ LinearMap.eqLocus (Submodule.subtype _ ∘ₗ w ∘ₗ u) (LinearMap.lsmul X.A _ z) :=
    Mod.spanDeg_le.2 fun g c m h => f.fromPush_injective N inj <| by
      simpa [w, u, Fintype.linearCombination_apply] using sum g (by simpa using c) _ (f.fromPush_mem h)
  exact mem_stable (u ∘ₗ Submodule.subtype _) w fun m => Subtype.ext (this m.2)

theorem _root_.GaussianVarieties.Embedded.Short.above {i : E ⟶ F} {π : F ⟶ H} (s : e.Short i π) :
    Injective (aboveMap e i) ∧ Function.Exact (aboveMap e i) (aboveMap e π) ∧ Surjective (aboveMap e π) := by
  have key {E : X.Mod} (P : Submodule X.A E) (m : e.above E 0) (h : ∀ g ∈ e.cone, E.proj g m ∈ P) : m.1 ∈ P :=
    E.mem_of_proj_mem fun g => (em _).elim (h g) fun n => e.proj_above m.2 (h := g) (by simpa) ▸ zero_mem _
  have lift {E F : X.Mod} (f : E ⟶ F) (m : e.above F 0) (h : ∀ g ∈ e.cone, ∃ n, f n = F.proj g m) : ∃ n, aboveMap e f n = m :=
    have ⟨n, a, b⟩ := key ((e.above E 0).map f.hom) m fun g c => (Mod.exists_preimage f (F.proj_mem ..) (h g c)).imp fun _ => .imp_left (mem_above · c)
    ⟨⟨n, a⟩, Subtype.ext b⟩
  have zero {E F : X.Mod} {f : E ⟶ F} {m} (z : aboveMap e f m = 0) (g) : f (E.proj g m) = 0 := by
    rw [← Mod.proj_hom, show f m = 0 from congr(($z).1), map_zero]
  exact ⟨(injective_iff_map_eq_zero _).2 fun m z => Subtype.ext (key ⊥ m fun g c => (s.exactAt c).inj _ (E.proj_mem ..) (zero z g)),
    fun m => ⟨fun z => lift i m fun g c => (s.exactAt c).exact _ (F.proj_mem ..) (zero z g), fun ⟨n, q⟩ => q ▸ Subtype.ext (s.zero n)⟩,
    fun m => lift π m fun g c => (s.exactAt c).onto _ (H.proj_mem ..)⟩

theorem _root_.GaussianVarieties.Embedded.Short.kills {i : E ⟶ F} {π : F ⟶ H} (s : e.Short i π) {n} (a : Stab e z F) (b : Kills w (n + 1) (.of X.A (e.above H 0))) :
    Kills (z * w) n (.of X.A (e.above E 0)) := .left (short s.above.1 s.above.2.1 s.above.2.2) (kills_of_stable a) b

theorem _root_.GaussianVarieties.Embedded.Short.retract {i : E ⟶ F} {π : F ⟶ H} (s : e.Short i π) (h : Stab e z H) :
    ∃ r : e.above F 0 →ₗ[X.A] e.above E 0, ∀ m : e.above F 0, π m = 0 → i (r m) = z • m.1 := by
  have ⟨a, b, c⟩ := s.above
  obtain ⟨u, q⟩ := exists_section_of_stable h c
  refine ⟨LinearMap.codRestrictOfInjective (z • .id - u ∘ₗ aboveMap e π) _ a fun m => (b _).1 (by simp [q]), fun m z => ?_⟩
  exact congr($(LinearMap.codRestrictOfInjective_comp_apply _ _ a _ m).1).trans (by simp [show aboveMap e π m = 0 from Subtype.ext z])

def Framed (x : X.System σ) (c : ℕ) (K E : X.Mod) : Prop := ∀ j, ∃ (ι : Idx) (φ : ι → E →ₗ[X.A] K) (v : ι → K →ₗ[X.A] E),
  (∀ i, φ i ∈ E.homDeg K (c • x.deg)) ∧ (∀ i, v i ∈ K.homDeg E (c • x.deg)) ∧ ∀ m, ∑ i, v i (φ i m) = x.val j ^ (2 * c) • m

variable [Fintype σ] {x : X.System σ} {c : ℕ}

theorem Framed.step (h : Framed x c K E) (hK : e.GoodFrom K (c • x.deg)) (hE : e.GoodFrom E 0) :
    ∃ (ι : Idx) (i : E ⟶ .pi fun _ : ι => K.twist (c • x.deg)), e.Short i (Mod.toQuot _ i.hom.range) ∧ Framed x (3 * c) K (Mod.coker i) := by
  classical
  choose ι φ v hφ hv sum using h
  let F : X.Mod := .pi fun _ : Σ j, ι j => K.twist (c • x.deg)
  let i : E ⟶ F := ⟨.pi fun r => φ r.1 r.2, fun h => Mod.mem_pi.2 fun _ => hφ _ _ _ _ h⟩
  have tors (m) (z : i m = 0) : m ∈ X.torsion E := fun a h => Ideal.radical_le_radical_iff (J := Ideal.torsionOf X.A E m) |>.2
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ⟨2 * c, (sum j m).symm.trans (sum_eq_zero fun r _ => (congrArg (v j r) (congrFun z ⟨j, r⟩)).trans (map_zero _))⟩)) (x.irr_le h)
  have null : X.Null i.hom.ker := fun m a h => (tors m m.2 a h).imp fun _ => Subtype.ext
  have hF : e.GoodFrom F 0 := fun v => Mod.good_pi.2 fun _ => Mod.good_twist.2 (hK.good v (by abel))
  refine ⟨.of (Σ j, ι j), i, ⟨hE, hF, fun w => ?_, fun m => (Submodule.Quotient.mk_eq_zero _).2 ⟨m, rfl⟩, .coker null⟩, fun j => ?_⟩
  · refine Mod.good₃ (f := F.incl i.hom.range) (g := F.toQuot _) Subtype.val_injective (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) ?_ (hF w)
    exact Mod.good₃ (f := E.incl i.hom.ker) (g := Mod.toImage i) Subtype.val_injective (fun m => Subtype.ext_iff.trans (i.hom.exact_subtype_ker_map m))
      (Mod.toImage_surjective i) ((Mod.good_of_null null).2 ((Submodule.eq_bot_iff _).2 fun m h => Subtype.ext ((hE w).eq_zero h (tors _ m.2)))) (hE w)
  let ρ : F →ₗ[X.A] F := x.val j ^ (2 * c) • .id - i.hom ∘ₗ ∑ r, v j r ∘ₗ LinearMap.proj (φ := fun _ : Σ j, ι j => K) ⟨j, r⟩
  have hρ (m : F) : ρ m = x.val j ^ (2 * c) • m - i (∑ r, v j r (m ⟨j, r⟩)) := congrArg (_ - i.hom ·) (LinearMap.sum_apply ..)
  refine ⟨.of (Σ j, ι j), fun r => LinearMap.proj (φ := fun _ => K) r ∘ₗ i.hom.range.liftQ ρ ?_,
    fun r => x.val j ^ (4 * c) • Submodule.mkQ _ ∘ₗ .single X.A (fun _ => K) r, ?_, fun r g m h => ?_, (Submodule.mkQ_surjective _).forall.2 fun m => ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact (hρ _).trans (sub_eq_zero.2 ((i.hom.map_smul ..).symm.trans (congrArg i.hom (sum j m).symm)))
  · rintro r g _ ⟨m, h, rfl⟩
    refine K.mem_of_eq (Mod.mem_pi.1 (show ρ m ∈ F.deg (g + c • x.deg + c • x.deg) from ?_) r) (by module)
    exact hρ m ▸ sub_mem (F.smul_mem' (X.pow_mem (x.mem j) _) h (by module)) (i.map_mem (sum_mem fun r _ => hv _ _ _ _ (Mod.mem_pi.1 h _)))
  · exact (Mod.coker i).smul_mem' (X.pow_mem (x.mem j) _) (Mod.mk_mem _ ((Mod.piIncl (fun _ => K.twist (c • x.deg)) r).map_mem (g := g - c • x.deg)
      (K.mem_of_eq h (by abel)))) (by module)
  · change ∑ r, x.val j ^ (4 * c) • i.hom.range.mkQ (Pi.single r (ρ m r)) = _
    rw [← smul_sum, ← map_sum, univ_sum_single, hρ, map_sub, (LinearMap.exact_map_mkQ_range i.hom).apply_apply_eq_zero, map_smul]; module

def Keeps (e : Embedded X S) (e' : Embedded Y T) (Φ : X.Mod ⥤ Y.Mod) : Prop := ∀ ⦃E F H : X.Mod⦄ [Module.Finite X.A E] [Module.Finite X.A F] [Module.Finite X.A H]
  ⦃i : E ⟶ F⦄ ⦃π : F ⟶ H⦄, e.Short i π → e'.Short (Φ.map i) (Φ.map π)

theorem Framed.stab {Φ : X.Mod ⥤ Y.Mod} [Φ.Additive] [Module.Finite X.A K] [Module.Finite X.A E] (h : Framed x c K E) (keeps : Keeps e e' Φ) (pos : x.deg ∈ e.cone)
    (hK : e.GoodFrom K (c • x.deg)) (hE : e.GoodFrom E 0) {z w : Y.A} {n} (kills : ∀ M, Kills w n M)
    (stab : ∀ b, c ≤ b → b ≤ 3 ^ n * c → Stab e' z (Φ.obj (K.twist (b • x.deg)))) : Stab e' (z ^ n * w) (Φ.obj E) := by
  suffices ∀ m, (∀ M, Kills w (n + m) M) → Kills (z ^ n * w) m (.of Y.A (e'.above (Φ.obj E) 0)) from (this 0 kills).stable
  clear kills
  induction n generalizing c E with intro m kills
  | zero => simpa using kills _
  | succ n ih =>
    obtain ⟨ι, i, s, h⟩ := h.step hK hE
    rw [pow_succ', mul_assoc]
    exact (keeps s).kills ((stab c le_rfl (Nat.le_mul_of_pos_left _ (by positivity))).of_sum _ _ (sum_map_pi Φ _))
      (ih h (hK.up (nsmul_mem pos (2 * c)) (by module)) s.right (fun b l k => stab b (by omega) (by rwa [pow_succ, mul_assoc])) _ (by rwa [← add_assoc, add_right_comm]))

variable (e) in
structure Weak (x : X.System σ) (c : ℕ) (E : X.Mod) : Prop where
  finite : Module.Finite X.A E
  good : e.GoodFrom E 0
  stab (j) : Stab e (x.val j ^ c) E

omit [Fintype σ] in
theorem Weak.mono (h : Weak e x c E) {c'} (l : c ≤ c') : Weak e x c' E := ⟨h.1, h.2, fun j => Ideal.pow_mem_of_pow_mem _ (h.3 j) l⟩

theorem short_above (h : e.GoodFrom E 0) : e.Short (E.incl (e.above E 0)) (0 : E ⟶ E.sub ⊥) :=
  .of h (fun _ => (Mod.good_of_null fun m => Subsingleton.elim (α := (⊥ : Submodule X.A E)) 0 m ▸ zero_mem _).2 (Subsingleton.elim ..)) (fun _ => rfl)
    fun _ c => ⟨fun _ _ h => Subtype.ext h, fun m h _ => ⟨⟨m, mem_above h c⟩, rfl⟩, fun m _ => ⟨0, Subtype.ext (Eq.symm m.2)⟩⟩

theorem Keeps.stab [IsNoetherianRing k] {Φ : X.Mod ⥤ Y.Mod} [Φ.Additive] [Module.Finite X.A E] (keeps : Keeps e e' Φ) (good : e.GoodFrom E 0) {z}
    (h : Stab e' z (Φ.obj (E.sub (e.above E 0)))) : Stab e' z (Φ.obj E) := by
  have ⟨a, b, _⟩ := (keeps (short_above good)).above
  let i := LinearEquiv.ofBijective _ ⟨a, fun m => (b m).1 (Subtype.ext (by simp [aboveMap]))⟩
  exact stable_of_sum (fun _ : Unit => i.symm.toLinearMap) (fun _ => i.toLinearMap) (by simp) h

variable (e) in
theorem exists_framed [IsNoetherianRing k] : ∀ᶠ a in Filter.atTop, ∀ u : S.ι → ℕ, (∀ i, 0 < u i) → ∀ E, Weak e (e.axes u) a E →
    Framed (e.axes u) a X.O (E.sub (e.above E 0)) := by
  obtain ⟨c, -, cover⟩ := e.exists_cover
  filter_upwards [eventually_le c] with a l u pos E h j
  have := h.finite
  have := cover E (a • e.unit u - e.unit c) (h.good.up (e.sub_mem_cone (l u pos)) (by rw [e.unit_times, zero_add]))
  rw [sub_add_cancel] at this
  obtain ⟨n, π, onto, -⟩ := this
  obtain ⟨r, q⟩ := h.stab j
  set x := e.axes u
  let B := E.sub (e.above E 0)
  have hx := X.pow_mem (x.mem j) a
  choose s hs using fun m : e.above E 0 => (Mod.spanDeg_le (S := π.hom.range.comap (LinearMap.lsmul X.A E (x.val j ^ a)))).2
    (fun g c m h => onto _ (by simpa [x, Embedded.axes] using c) _ (E.smul_mem hx h)) m.2
  have mem (i) : π (Pi.single i 1) ∈ E.deg (a • x.deg) :=
    π.map_mem ((Mod.piIncl (fun _ => X.O.twist _) i).map_mem (X.O.mem_of_eq X.one_mem (add_neg_cancel _).symm))
  let v (i) : e.above E 0 := ⟨_, mem_above (mem i) (e.smul_mem_cone a u)⟩
  let ψ := Finsupp.linearCombination X.A s ∘ₗ r
  have sum (m : e.above E 0) : ∑ i, ψ m i • v i = x.val j ^ (2 * a) • m := Subtype.ext <| by
    have : π.hom ∘ₗ Finsupp.linearCombination X.A s = x.val j ^ a • Submodule.subtype _ ∘ₗ Finsupp.linearCombination X.A id := Finsupp.lhom_ext fun m c => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.linearCombination_single, map_smul, hs]; exact smul_comm ..
    refine .trans ?_ ((LinearMap.congr_fun this (r m)).trans (by simp [q, two_mul, pow_add, mul_smul]))
    simp only [Submodule.coe_sum, Submodule.coe_smul, v, ← π.hom.map_smul, ← map_sum]
    exact congrArg π.hom (pi_eq_sum_univ' (ψ m)).symm
  choose φ hφ using fun i => B.exists_homDeg X.O (LinearMap.proj (φ := fun _ => X.A) i ∘ₗ ψ) (a • x.deg)
  refine ⟨.of (Fin n), φ, fun i => .toSpanSingleton _ _ (v i), fun i g m h => hφ i h ▸ X.O.proj_mem .., fun i g f h => B.smul_mem h (mem i),
    B.induction (fun g m h => ?_) fun _ _ a b => by simp only [map_add, sum_add_distrib, a, b, smul_add]⟩
  rw [← B.proj_of_mem (B.smul_mem (X.pow_mem (x.mem j) (2 * a)) h), ← sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [B.proj_smul_right (m := v i) (mem i), hφ i h, show (2 * a) • x.deg + g - a • x.deg = g + a • x.deg by module]; rfl

variable (e) in
def Syzygy (x : X.System σ) (c : ℕ) : ℕ → X.Mod → Prop
  | 0, _ => True
  | n + 1, E => ∃ (F H : X.Mod) (i : E ⟶ F) (π : F ⟶ H), e.Short i π ∧ Weak e x c F ∧ Module.Finite X.A H ∧ Syzygy x c n H

omit [Fintype σ]

theorem Syzygy.mono {c'} (l : c ≤ c') : ∀ {n E}, Syzygy e x c n E → Syzygy e x c' n E
  | 0, _, _ => trivial
  | _ + 1, _, ⟨_, _, _, _, s, w, f, h⟩ => ⟨_, _, _, _, s, w.mono l, f, h.mono l⟩

theorem Syzygy.map {Φ : X.Mod ⥤ X.Mod} (keeps : Keeps e e Φ) {c'} (weak : ∀ E, Weak e x c E → Weak e x c' (Φ.obj E))
    (fin : ∀ E : X.Mod, Module.Finite X.A E → Module.Finite X.A (Φ.obj E)) : ∀ {n} {E : X.Mod}, Module.Finite X.A E → Syzygy e x c n E → Syzygy e x c' n (Φ.obj E)
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _, _, s, w, f, h⟩ => have := w.finite; ⟨_, _, _, _, keeps s, weak _ w, fin _ f, h.map keeps weak fin f⟩

theorem Syzygy.stab {n r} (h : Syzygy e x c r E) (l : n ≤ r) (kills : ∀ M, Kills w n M) (j) : Stab e ((x.val j ^ c) ^ n * w) E := by
  suffices ∀ m, (∀ M, Kills w (n + m) M) → Kills ((x.val j ^ c) ^ n * w) m (.of X.A (e.above E 0)) from (this 0 kills).stable
  clear kills
  induction n generalizing r E with intro m kills
  | zero => simpa using kills _
  | succ n ih =>
    obtain _ | r := r; omega
    obtain ⟨_, _, _, _, s, w, -, h⟩ := h
    rw [pow_succ', mul_assoc]
    exact s.kills (w.stab j) (ih h (by omega) _ (by rwa [← add_assoc, add_right_comm]))

end GaussianVarieties.Jets
