import Gln.GaussianModel.Varieties.Fibre.FormalJets.Main
import Gln.GaussianModel.Varieties.Jets.ThickDiagonalColumns

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Fibre
open RamanujanBound RamanujanBound.Variety Function Jets Filter Contract Finset Matrix
open CategoryTheory hiding Mod

variable {A : Type} [CommRing A] {X : Variety A} {S : Blocks} [e : Embedded X S] {u : S.ι → ℕ} {a b : ℕ}

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)

theorem stab_jetOf {d N : ℕ} {w} (f : Jets.Frame X (e.thick u) ((b + d) • e.unit u) ((N + a) • e.unit u) w) : Stab e w ((jetOf X u a b).obj (X.O.twist (d • e.unit u))) := by
  let σ := (X.snd X).pair (X.fst X)
  let L := X.O.twist (d • e.unit u)
  let ι := toThickening₂ L (.id X) (e.thick u)
  let o : (X.snd X).pull L →ₗ[(X.prod X).A] (X.prod X).A := (X.snd X).descLin (𝔶).toSemilinearMap
  have I : (e.thick u).map (cross (.id X)).ring = e.thick u := by rw [cross_id, Ideal.map_id]
  refine stab_push _ (fun _ _ => congrArg Prod.fst) (((thicken (.id X) (e.thick u)).obj L).twist (a • e.unit u, b • e.unit u))
    (fun r => QuotientAddGroup.lift _ ((f.D r).hom.comp (σ.ring.toAddMonoidHom.comp o.toAddMonoidHom))
      fun _ m => f.kills r _ (swap_mem_thick X (((Ideal.mul_top _).trans I).le (Submodule.smul_top_le_comap_smul_top _ o m))))
    (fun r => σ.ring (f.v r) • ι 1) (fun r x => (Submodule.mkQ_surjective _).forall.2 fun ξ => ?_) (fun _ => e.smul_mem_cone N u) (fun r => ?_) ?_
  · change (f.D r).hom (σ.ring (o (𝔵 x • ξ))) = x * (f.D r).hom (σ.ring (o ξ))
    rw [o.map_smul, smul_eq_mul, map_mul, pair_fst, FirstVariableOperator.map_mul]
  · exact ((thicken (.id X) (e.thick u)).obj L).smul_mem' (σ.map_mem (f.v_mem r)) (Mod.mk_mem _ ((X.snd X).toPull_mem (M := L) (X.O.mem_of_eq X.one_mem (neg_add_cancel _).symm)))
      (Prod.ext (show 0 + (N + a) • e.unit u + 0 = N • e.unit u + a • e.unit u by module) (show (b + d) • e.unit u + 0 + -(d • e.unit u) = 0 + b • e.unit u by module))
  rintro g - _ ⟨ξ, m, rfl⟩
  have q : o ξ • ι 1 = Submodule.mkQ _ ξ := LinearMap.congr_fun (Map.Pull.ext _ (u := o.smulRight (ι 1)) (v := Submodule.mkQ _) fun m =>
    (congrArg (· • ι 1) (show o ((X.snd X).toPull L m) = 𝔶 m from Map.descLin_toPull ..)).trans ((ι.map_smulₛₗ m 1).symm.trans (congrArg ι (mul_one (M := X.A) m)))) ξ
  change ∑ r, 𝔵 ((f.D r).hom (σ.ring (o ξ))) • σ.ring (f.v r) • ι 1 = 𝔵 w • Submodule.mkQ _ ξ
  rw [← q, sum_congr rfl fun _ _ => smul_smul .., ← sum_smul, smul_smul, eq_comm, ← sub_eq_zero, ← sub_smul]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul (I.ge ?_) trivial)
  refine box_deg_induction (r := o ξ) (((X.snd X).pullLine _).hom.map_mem m) (fun x _ y m => ?_)
    fun _ _ a b => by convert add_mem a b using 1; simp only [map_add, add_mul, sum_add_distrib]; ring
  convert Ideal.mul_mem_left _ (𝔵 x) (swap_mem_thick X (f.sum y (X.O.mem_of_eq m (show 0 + b • e.unit u + d • e.unit u = _ by module)))) using 1
  simp only [σ, map_sub, map_sum, map_mul, pair_fst, pair_snd, mul_comm (𝔵 y), FirstVariableOperator.map_mul, mul_sub, mul_sum, mul_assoc]; ring

variable [base : Base X] (X)

theorem eventually_weak_jetOf : ∀ᶠ a in atTop, ∀ b ≥ a, ∀ c, ∃ c', ∀ u, (∀ i, 0 < u i) → ∀ n (E : X.Mod), Module.Finite X.A E → Jets.Syzygy e (e.axes u) c n E →
    Jets.Syzygy e (e.axes u) c' n ((jetOf X u a b).obj E) := by
  have := base.noetherian
  obtain ⟨c₀, C, frame⟩ := exists_frame X
  obtain ⟨n, d, kills⟩ := exists_kills X
  obtain ⟨c₁, c₂, good⟩ := exists_good_thicken (.id X) fun _ => id
  filter_upwards [eventually_size c₀, eventually_room (X := X) c₁, eventually_room (X := X) c₂] with a le r₁ r₂ b big c
  obtain ⟨c, l, framed, line⟩ := ((eventually_ge_atTop c).and ((exists_framed e).and (eventually_goodFrom _ X.O))).exists
  refine ⟨(C * (b + 3 ^ n * c) + a) * 2 * n + d, fun u pos _ _ => ?_⟩
  let Φ := thicken (.id X) (e.thick u) ⋙ Mod.twistFunctor (X := X.prod X) (a • e.unit u, b • e.unit u)
  have cone (g) (c : g ∈ e.cone) := (e.mem_cone_prod (e' := e) (g := (X.fst X).deg g)).2 ⟨c, zero_mem _⟩
  have reg {E : X.Mod} [Module.Finite X.A E] (r : e.GoodFrom E 0) : (Embedded.prod (e := e) (e' := e)).GoodFrom (Φ.obj E) 0 := fun v => Mod.good_twist.2 <|
    good _ (0 + e.unit (v ∘ .inl) + a • e.unit u) (0 + e.unit (v ∘ .inr) + b • e.unit u)
      (by convert add_mem (e.unit_mem_cone (v ∘ .inl)) (r₁ a le_rfl u pos) using 1; abel) E
      (r.up (add_mem (e.unit_mem_cone (v ∘ .inr)) (r₂ b big u pos)) (by change _ = _ - e.unit u; abel))
  have keeps : Keeps e e (jetOf X u a b) := fun _ _ _ _ _ _ i π s => Embedded.Short.push (i := Φ.map i) (π := Φ.map π) ⟨reg s.left, reg s.middle, reg s.right,
    fun m => congrArg (·.hom m) (show Φ.map i ≫ Φ.map π = 0 by rw [← Φ.map_comp, Mod.hom_ext (f := i ≫ π) (g := 0) s.zero, Φ.map_zero]),
    shortExact_map (thicken (.id X) (e.thick u)) exactOn_thicken i π s.zero s.out⟩ _ cone
  have fin (E : X.Mod) (_ : Module.Finite X.A E) : Module.Finite X.A ((jetOf X u a b).obj E) := finite_push _ (fun _ _ => congrArg Prod.fst) (fun g r m =>
    (exists_snd e g _ ((X.prod X).O.mem_of_eq (((X.snd X).pair (X.fst X)).map_mem m) (Prod.ext (add_zero _) (add_zero _)))).imp fun x q => by
      rw [← pair_snd (X.snd X), q]
      exact box_induction (by simp only [map_mul, pair_fst, pair_snd, implies_true]) (fun _ _ a b => by simp only [map_add, a, b]) r)
    (((thicken (.id X) (e.thick u)).obj E).twist _)
  refine Jets.Syzygy.map keeps (fun E w => ?_) fin
  have := w.finite
  refine ⟨fin E this, (reg w.good).push _ cone, fun j => keeps.stab w.good ?_⟩
  rw [pow_add, pow_mul]
  refine (framed _ pos E (w.mono l)).stab keeps (e.unit_mem_cone _) (line _ pos) (short_above w.good).left (kills _ pos j) fun r _ l => ?_
  obtain ⟨f⟩ := frame u ((b + r) • u) ((C * (b + r) + a) • u) ((le ⟨u, u, pos, le_rfl⟩).trans (nsmul_le_nsmul_left zero_le (by omega)))
    (by rw [smul_smul]; exact nsmul_le_nsmul_left zero_le le_self_add) (S.axis j)
  rw [e.unit_times, e.unit_times, mon_smul, ← axes_val, ← pow_mul] at f
  exact Ideal.pow_mem_of_pow_mem _ (stab_jetOf f) (by gcongr)

variable [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar]

variable {X} in
def _root_.GaussianVarieties.Contract.Ord.Summand (E : Ord X) (u) (c : ℕ) := ∀ j, ∃ ρ : Matrix (Word X u E.word) (Word X u E.word) X.A,
  (∀ i, ρ i ∈ E.deg u c) ∧ ∀ b : ℕ, c ≤ b → ∀ f ∈ E.deg u b, f ᵥ* ρ = (e.axes u).val j ^ c • f

variable {X} in
theorem Models.summand {E : Ord X} {K F H : X.Mod} {μ : K ⟶ _} (h : Models u a (E.set u) μ) {r : _ ⟶ F} {π : F ⟶ H} (s : e.Short (μ ≫ r) π) {c}
    (stab : ∀ j, Stab e ((e.axes u).val j ^ c) H) : E.Summand u (c + a) := fun j => by
  obtain ⟨t, back⟩ := s.retract (stab j)
  have hx := X.pow_mem ((e.axes u).mem j)
  set x := (e.axes u).val j
  let v (i : Word X u E.word) : e.above (.pi fun _ => X.O.twist (a • e.unit u)) 0 :=
    ⟨_, mem_above ((Mod.piIncl (fun _ => X.O.twist (a • e.unit u)) i).map_mem (X.O.mem_of_eq (hx a) (zero_add _).symm)) (zero_mem _)⟩
  let n (i) : K := t (aboveMap e r (v i))
  refine ⟨.of fun i => μ (K.proj (c • e.unit u) (n i)), fun i => (h.image c).ge ⟨_, K.proj_mem .., rfl⟩, fun b l f k => ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (le_add_self.trans l)
  obtain ⟨m, hm, rfl⟩ := (h.image b).le k
  let m' : e.above K 0 := ⟨m, mem_above hm (e.smul_mem_cone ..)⟩
  have p : ∑ i, (μ m i : X.A) • v i = x ^ a • aboveMap e μ m' := Subtype.ext <| (Submodule.coe_sum ..).trans <|
    .trans (sum_congr rfl fun i _ => (Pi.single_smul' ..).symm.trans (congrArg _ (mul_comm (G := X.A) ..))) (univ_sum_single _)
  have q : t (aboveMap e r (aboveMap e μ m')) = x ^ c • m' := s.above.1 (Subtype.ext ((back _ (s.zero m)).trans ((μ ≫ r).hom.map_smul _ m).symm))
  replace p := congrArg (Submodule.subtype _ ∘ₗ t ∘ₗ aboveMap e r) p
  simp only [map_sum, LinearMap.map_smul, LinearMap.comp_apply, q, smul_smul, ← pow_add, add_comm a] at p
  replace p := congrArg μ.hom ((congrArg _ p).trans (K.proj_of_mem (K.smul_mem (hx (c + a)) hm)))
  rw [map_sum, map_sum, LinearMap.map_smul] at p
  refine (vecMul_eq_sum ..).trans (.trans (sum_congr rfl fun i _ => ?_) p)
  rw [K.proj_smul (Models.mem hm i), LinearMap.map_smul, show (c + a) • (e.axes u).deg + b • e.unit u - (b + a) • e.unit u = c • e.unit u by
    simp only [Embedded.axes]; module]; rfl

theorem exists_summand : ∃ n, ∀ᶠ a in atTop, ∀ (k c₀ d : ℕ) (w : List ℕ), n ≤ k + w.length → (∀ b ∈ d :: w, 2 * a ≤ b) → ∃ c, ∀ u, (∀ i, 0 < u i) → ∀ (E : Ord X) M,
    E.Models a u M ∧ Jets.Syzygy e (e.axes u) c₀ k M → ((d :: w).foldr (fun d E => E.omega d) E).Summand u (c + a) := by
  obtain ⟨n, C, kills⟩ := exists_kills X
  use n
  filter_upwards [eventually_roomy X, eventually_weak_jetOf X] with a R weak k c₀
  have key (w : List ℕ) (big : ∀ d ∈ w, 2 * a ≤ d) : ∃ c, ∀ u, (∀ i, 0 < u i) → ∀ (E : Ord X) M, E.Models a u M ∧ Jets.Syzygy e (e.axes u) c₀ k M →
      ∃ K, (w.foldr (fun d E => E.omega d) E).Models a u K ∧ Jets.Syzygy e (e.axes u) c (k + w.length) K := by
    induction w with
    | nil => exact ⟨c₀, fun _ _ _ M h => ⟨M, h⟩⟩
    | cons d w ih =>
      obtain ⟨l, rest⟩ := List.forall_mem_cons.1 big
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show a ≤ d by omega)
      obtain ⟨c, ih⟩ := ih rest
      obtain ⟨c, weak⟩ := weak b (by omega) c
      refine ⟨c + a, fun u pos E M h => ?_⟩
      obtain ⟨M, ⟨ν, h⟩, syz⟩ := ih u pos E M h
      obtain ⟨K, μ, i, π, m, s, -⟩ := h.omega' (b := b) R pos (by omega)
      refine ⟨K, ⟨μ, m⟩, _, _, i, π, s, Weak.mono ⟨((nice_line (R.line pos)).pi _).finite, s.middle, fun j => ?_⟩ le_add_self,
        ((R.jet pos (by omega)).nice h.nice).finite, (weak u pos _ M h.nice.finite syz).mono le_self_add⟩
      exact Stab.of_sum (F := X.O.twist (a • e.unit u)) (mem_stable (F := X.A) (Submodule.subtype _) (.toSpanSingleton _ _
        ⟨_, mem_above (E := X.O.twist _) (X.O.mem_of_eq (X.pow_mem ((e.axes u).mem j) a) (zero_add _).symm) (zero_mem _)⟩) fun _ => Subtype.ext (mul_comm (G := X.A) ..))
        _ _ (sum_map_pi (𝟭 _) _)
  intro d w long big
  obtain ⟨l, rest⟩ := List.forall_mem_cons.1 big
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show a ≤ d by omega)
  obtain ⟨c, key⟩ := key w rest
  obtain ⟨c, weak⟩ := weak b (by omega) c
  refine ⟨c * n + C, fun u pos E M h => ?_⟩
  obtain ⟨M, ⟨ν, h⟩, syz⟩ := key u pos E M h
  obtain ⟨K, μ, _, π, m, s, r, rfl⟩ := h.omega' (b := b) R pos (by omega)
  exact Models.summand (E := Ord.omega _ _) m s fun j => by
    rw [pow_add, pow_mul]; exact (weak u pos _ M h.nice.finite syz).stab long (kills u pos j) j

theorem eventually_summand : ∀ᶠ a in atTop, ∀ᶠ l in atTop, ∀ w : List ℕ, w.length = l → (∀ d ∈ w, 2 * a ≤ d) → ∃ c, ∀ u, (∀ i, 0 < u i) → ∀ (E : Ord X) M,
    E.Models a u M → (w.foldr (fun d E => E.omega d) E).Summand u (c + a) :=
  have ⟨n, h⟩ := exists_summand X
  h.mono fun _ h => (eventually_gt_atTop n).mono fun _ long w l big => by
    obtain _ | ⟨d, w⟩ := w <;> subst l; simp at long
    exact (h 0 0 d w (by simpa using long) big).imp fun _ h u p E M m => h u p E M ⟨m, trivial⟩

theorem eventually_summand_word : ∀ᶠ a in atTop, ∀ w : List ℕ, (∀ d ∈ w, 2 * a ≤ d) → ∃ c, ∀ u, (∀ i, 0 < u i) → (Ord.ofWord X w).Summand u (c + a) := by
  obtain ⟨n, h⟩ := exists_summand X
  filter_upwards [h, eventually_roomy X] with a h R
  rintro (_ | ⟨d, w⟩) big
  · exact ⟨0, fun u _ j => ⟨(e.axes u).val j ^ (0 + a) • 1, fun _ => ⟨trivial, fun _ =>
      Set.mem_of_eq_of_mem (mul_one _) (X.O.mem_of_eq (X.pow_mem ((e.axes u).mem j) _) (natCast_zsmul ..).symm)⟩, by simp [Matrix.vecMul_smul]⟩⟩
  refine (h n a d w le_self_add big).imp fun c h u pos => h u pos _ _ ⟨R.unit pos, ?_⟩
  have O : Weak e (e.axes u) a (X.O.twist (a • e.unit u)) := ⟨inferInstance, (nice_line (R.line pos)).good, fun j => mem_stable (F := X.A) (Submodule.subtype _) (.toSpanSingleton _ _
    ⟨_, mem_above (E := X.O.twist _) (X.O.mem_of_eq (X.pow_mem ((e.axes u).mem j) a) (zero_add _).symm) (zero_mem _)⟩) fun _ => Subtype.ext (mul_comm (G := X.A) ..)⟩
  have z := (nice_line (R.line pos)).pi Empty
  have Z : Weak e (e.axes u) a _ := ⟨z.finite, z.good, fun j => (O.3 j).of_sum _ _ (sum_map_pi (𝟭 _) _)⟩
  suffices ∀ n F, Weak e (e.axes u) a F → Jets.Syzygy e (e.axes u) a n F from this n _ O
  exact Nat.rec (fun _ _ => trivial) fun n ih F w => ⟨F, _, 𝟙 F, 0, ⟨w.2, w.2, z.good, fun _ => rfl,
    .of_exact injective_id (fun m => ⟨fun _ => ⟨m, rfl⟩, fun _ => rfl⟩) fun _ => ⟨0, funext nofun⟩⟩, w, z.finite, ih _ Z⟩

end GaussianVarieties.Fibre
