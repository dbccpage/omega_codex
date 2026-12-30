import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.SharedEmbeddings
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.MaassForms.RichFields.Mixture

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α N : Type} [Finite ι] [Finite κ] {T : Set Site} {θ : ℝ}

theorem rk_red_mix [Fintype α] {P : Partition K α} {P' : Partition K.Res α} (e : ∀ a, ValuedField.red (P a) = P' a) (o : P.In (On T))
    {X : α → K.Sub ι} (x : ∀ a, On Tᶜ (X a)) (f : Mat ι κ) : rk ((ValuedField.red (P.mix X)).map f) = ∑ a, rk (P a) * rk ((ValuedField.red (X a)).map f) := by
  have o' : P'.In (On T) := fun a => e a ▸ Point.on _ (o a)
  rw [Point.map_mix _ e fun a => o.off (x a), ← P'.mix_map _ fun a => o'.off (Point.on _ (x a)), P'.rk_mix fun a => o'.off (Class.map _ (Point.on _ (x a)))]
  simp only [← e, Spec.rk_eq]

theorem test_mix [Fintype α] {P : Partition K α} {P' : Partition K.Res α} (e : ∀ a, ValuedField.red (P a) = P' a) (o : P.In (On T))
    {X : α → K.Sub ι} (x : ∀ a, On Tᶜ (X a)) (f : Mat ι κ) (p : 0 < θ) : test θ f (P.mix X) = ∑ a, rk (P a) * test θ f (X a) := by
  have k (t) (X : K.Sub ι) : lead t ((lat X).map f) = (ValuedField.red (X.comap .fst ⊓ (scalarRel (-t)).comap (f.prod 1))).map .snd := by
    rw [← fib_lat_map, lead, ← fib_inf_ball, twist_eq_relImage]; congr 1
    ext; rw [mem_map_snd, lat, lat, ← ball_prod]; simp [-ball_prod, -rel_scalarRel]; tauto
  simp only [test_eq_integral _ _ p, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun a _ => .const_mul (Monotone.intervalIntegrable fun _ _ _ => by gcongr) _]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have s : On Tᶜ ((scalarRel (-(t * θ)) : K.Sub _).comap (f.prod (1 : Mat κ κ))) := Class.comap _ (by simp)
  simp only [k, ← P.mix_comap, ← P.mix_inf_const _ (o.off s)]
  exact rk_red_mix e o (fun a => Class.inf _ (Class.comap _ (x a)) s) _

theorem exists_test_fin (f : Mat ι κ) : ∃ (n m : ℕ) (f' : Mat (Fin n) (Fin m)) (g : _), ∀ (X : K.Sub ι) θ, test θ f' (X.comap g) = test θ f X := by
  obtain ⟨n, ⟨a⟩⟩ := Finite.exists_equiv_fin ι; obtain ⟨m, ⟨b⟩⟩ := Finite.exists_equiv_fin κ
  have r {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) (t) : (ball t : K.Mod ι).comap (.pull e) = ball t := by
    rw [← ball_pow, ← ball_pow (ι := κ)]; ext; simp [-ball_pow, e.surjective.forall]
  refine ⟨n, m, (Mat.pull b.symm).comp (f.comp (.pull a)), .pull a, fun X θ => ?_⟩
  have : (lat (X.comap (.pull a))).map (.pull a) = lat X := by
    rw [lat, Hom.map_comap, ← r a, ← Lin.Sub.comap_inf]
    exact le_antisymm (map_le_iff.2 le_rfl) fun x m => ⟨x ∘ a.symm, by simpa [lat] using m, by simp⟩
  rw [test, ← Lin.Sub.map_map, ← Lin.Sub.map_map, this, len_map .., r, test]

variable (K T) in
structure Cuts where
  size : ℕ → ℕ
  part (n) : Partition K (Fin (size n))
  res (n) : Partition K.Res (Fin (size n))
  red_eq (n k) : ValuedField.red (part n k) = res n k
  «on» (n) : (part n).In (On T)

def Cuts.Splits (c : Cuts K T) (a : ℕ → N) (Y : Option N → K.Sub ι) : Prop :=
  (∀ x : N, On Tᶜ (Y x)) ∧ Tendsto (fun n => (c.part n).mix fun k => Y (a k)) atTop (𝓝 (Y none))

namespace Cuts.Splits
variable {c : Cuts K T} {a : ℕ → N} {Y : Option N → K.Sub ι}

theorem const {X : K.Sub ι} (o : On Tᶜ X) : c.Splits a fun _ => X := ⟨fun _ => o, by simp [Partition.mix_const _ ((c.on _).off o)]⟩

theorem copy (h : c.Splits a Y) {g : Equiv.Perm Site} (e : ∀ s ∈ T, g s = s) : c.Splits a fun x => perm g (Y x) :=
  ⟨fun x => on_perm_off e (h.1 x), (((perm g).continuous.tendsto _).comp h.2).congr fun n => (c.on n).perm_mix e _⟩

theorem eval {σ : α → Type} [∀ g, Finite (σ g)] {Y : ∀ g, Option N → K.Sub (σ g)} (h : ∀ g, c.Splits a (Y g)) (e : Expr (⊥ : Class K) σ ι) :
    c.Splits a fun x => e.eval (.id _) (Y · x) := by
  have k : On Tᶜ e.K := bot_le (a := On Tᶜ) e.const
  have s (x) := (On Tᶜ).sigma fun j => (h (e.g j)).1 x
  refine ⟨fun x => Class.relImage _ k (s x), (((e.continuous_eval _).tendsto _).comp (tendsto_pi_nhds.2 fun g => (h g).2)).congr fun n => ?_⟩
  simp only [Expr.eval, PHom.id_apply, Function.comp_apply]
  rw [Partition.mix_relImage _ (fun _ => (c.on n).off k) fun _ => (c.on n).off (s _), Partition.mix_const _ ((c.on n).off k), Partition.mix_sigma]

theorem inf {Z} (h : c.Splits a Y) (k : c.Splits a Z) : c.Splits a fun x => Y x ⊓ Z x :=
  ⟨fun x => Class.inf _ (h.1 x) (k.1 x), (h.2.inf_nhds k.2).congr fun _ => (Partition.mix_inf ..).symm⟩

theorem map (h : c.Splits a Y) (f : Mat ι κ) : c.Splits a fun x => (Y x).map f :=
  ⟨fun x => Class.map _ (h.1 x), (((continuous_map f).tendsto _).comp h.2).congr fun n => (Partition.mix_map _ f fun _ => (c.on n).off (h.1 _)).symm⟩

theorem comap (h : c.Splits a Y) (f : Mat κ ι) : c.Splits a fun x => (Y x).comap f :=
  ⟨fun x => Class.comap _ (h.1 x), (((continuous_comap f).tendsto _).comp h.2).congr fun _ => (Partition.mix_comap ..).symm⟩

end Cuts.Splits

variable {l : Filter N} {D : N → N → Prop} (apart : ∀ y, ∀ᶠ x in l, D y x)
include apart

theorem tendsto_of_mean {Y : Option N → K.Sub ι} (h : ∀ a : ℕ → N, (∀ m n, m < n → D (a m) (a n)) → ∃ c : Cuts K T, c.Splits a Y) {f : K.Sub ι → ℝ}
    (ct : Continuous f) (e : ∀ (c : Cuts K T) n X, (∀ k, On Tᶜ (X k)) → f ((c.part n).mix X) = ∑ k, rk (c.part n k) * f (X k)) :
    Tendsto (fun x : N => f (Y x)) l (𝓝 (f (Y none))) := by
  have k {s : Set ℝ} (cl : IsClosed s) (v : Convex ℝ s) (q : ∃ᶠ x : N in l, f (Y x) ∈ s) : f (Y none) ∈ s := by
    obtain ⟨a, m, d⟩ := exists_seq_of_forall_finset_exists (fun x : N => f (Y x) ∈ s) D fun s _ =>
      (q.and_eventually (s.eventually_all.2 fun y _ => apart y)).exists
    obtain ⟨c, h⟩ := h a d
    refine cl.mem_of_tendsto ((ct.tendsto _).comp h.2) (.of_forall fun n => ?_)
    rw [Function.comp_apply, e c n _ fun _ => h.1 _]
    exact v.sum_mem (fun _ _ => rk_nonneg _) (c.part n).sum_rk fun _ _ => m _
  refine tendsto_order.2 ⟨fun r => ?_, fun r => ?_⟩ <;> contrapose!
  exacts [k isClosed_Iic (convex_Iic r), k isClosed_Ici (convex_Ici r)]

variable [CountableInterFilter l]

theorem eventually_test {Y : Option N → K.Sub ι} (h : ∀ a : ℕ → N, (∀ m n, m < n → D (a m) (a n)) → ∃ c : Cuts K T, c.Splits a Y) (f : Mat ι κ) :
    ∀ᶠ x : N in l, ∀ θ > 0, test θ f (Y none) = test θ f (Y x) := by
  have := eventually_countable_forall.2 fun θ : ℚ => eventually_imp_distrib_left.2 fun p : (0 : ℝ) < θ => eventually_countable_forall.2 fun n : ℕ =>
    Metric.tendsto_nhds.1 (tendsto_of_mean apart h (lipschitz_test f p).continuous fun c n _ x => test_mix (c.red_eq n) (c.on n) x f p) _ (n.one_div_pos_of_nat)
  have c (X : K.Sub ι) : ContinuousOn (test · f X) (.Ioi 0) := fun _ p => (continuousAt_test f X p).continuousWithinAt
  refine this.mono fun x h => Set.EqOn.of_subset_closure ?_ (c _) (c _) Set.inter_subset_left (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioi)
  rintro _ ⟨p, θ, rfl⟩
  exact (dist_le_zero.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => (h θ p n).le)).symm

theorem eventually_shared [Countable α] {σ : α → Type} [∀ g, Finite (σ g)] {Y : ∀ g, Option N → K.Sub (σ g)} (t : T.Countable)
    (fin : ∀ g, ∃ U : Set Site, U.Finite ∧ ∀ x, On U (Y g x)) (o : ∀ g (x : N), On Tᶜ (Y g x))
    (h : ∀ a : ℕ → N, (∀ m n, m < n → D (a m) (a n)) → ∃ c : Cuts K T, ∀ g, c.Splits a (Y g)) :
    ∀ᶠ x : N in l, ∃ (F : SubField K) (φ : Shared K T F), ∀ g, F (Y g x) ∧ φ (Y g x) = Y g none := by
  choose U u on using fin
  obtain ⟨V, c, v, d⟩ := exists_infinite_off t
  choose G _ pos using fun g => exists_positions (u g) (t.union c) (v.mono Set.subset_union_right)
  let A (x : Option N) (p : α × {g : Equiv.Perm Site // ∀ s ∈ T, g s = s}) := perm p.2.1 (Y p.1 x)
  let Good {n} (Z : Option N → K.Sub (Fin n)) := ∀ a : ℕ → N, (∀ m n, m < n → D (a m) (a n)) → ∃ c : Cuts K T, c.Splits a Z
  have fix {ι : Type} [Finite ι] {X : K.Sub ι} (x : (⊥ : Class K) X) (g) : perm g X = X := On.fixed (bot_le (a := On ∅) x) nofun
  have : ∀ᶠ x : N in l, ∀ (n m k) (f : Mat (Fin n) (Fin m)) (p : Fin k → α × ℕ), ∀ C ∈ {C | (⊥ : Class K) C},
      let Z x := relImage C (.sigma fun j => perm (G (p j).1 (p j).2) (Y (p j).1 x)); Good Z → ∀ θ > 0, test θ f (Z none) = test θ f (Z x) := by
    iterate 5 refine eventually_countable_forall.2 fun _ => ?_
    exact (eventually_countable_ball (Class.isCountable_bot _)).2 fun C _ => eventually_imp_distrib_left.2 fun g => eventually_test apart g _
  refine this.mono fun x k => ?_
  have same {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (e : Expr (⊥ : Class K) _ ι) :
      ∀ θ > 0, test θ f (e.eval (.id _) (A none)) = test θ f (e.eval (.id _) (A x)) := by
    obtain ⟨n, m, f, g, r⟩ := exists_test_fin (K := K) f
    obtain ⟨e, q⟩ := e.exists_comap g
    obtain ⟨s, ⟨i⟩⟩ := Finite.exists_equiv_fin e.α
    obtain ⟨w, a, b⟩ := exists_perm_into t (Set.countable_iUnion fun j => ((u (e.g j).1).image (e.g j).2.1).countable) v d
    choose p z using fun j => pos (e.g j).1 (w * (e.g j).2.1) (Set.image_subset_iff.2 fun s m => b ⟨_, Set.mem_iUnion.2 ⟨j, s, m, rfl⟩, rfl⟩)
    let y : (Σ j, σ (e.g (i.symm j)).1) ≃ Σ j, σ (e.g j).1 := .sigmaCongrLeft i.symm (β := fun j => σ (e.g j).1)
    have eq (x) : relImage (e.K.relComp (relOfMat (.pull y)).relSymm) (.sigma fun j => perm (G (e.g (i.symm j)).1 (p (i.symm j))) (Y _ x)) =
        perm w (e.eval (.id _) (A x)) := by
      simp only [Expr.eval, Hom.map_relImage, PHom.id_apply, fix e.const, relImage_relComp, On.congr (on _ x) (z _)]; congr 1
      ext; simp [i.symm.surjective.forall, A, y, perm_mul]
    have := k n m s f (fun j => ((e.g (i.symm j)).1, p (i.symm j))) _ (Class.relComp _ e.const (Class.relSymm _ (Class.relOfMat (f := .pull y) _)))
    simp only [eq, test_perm] at this; simp only [← r, ← q]
    exact this fun _ d => (h _ d).imp fun _ h => .copy (.eval (fun p => (h p.1).copy p.2.2) e) a
  obtain ⟨F, φ, r⟩ := Shared.exists_of_matching t
    { Rel X X' := ∃ e : Expr (⊥ : Class K) _ _, e.eval (.id _) (A x) = X ∧ e.eval (.id _) (A none) = X'
      top := (Expr.exists_const _ (Class.top _)).imp fun _ h => ⟨h _ _, h _ _⟩
      inf := fun ⟨e, a⟩ ⟨e', b⟩ => (e.exists_inf e').imp fun _ h => by simp only [h, a, b, and_self]
      map f _ _ := fun ⟨e, a⟩ => (e.exists_map f).imp fun _ h => by simp only [h, a, and_self]
      comap f _ _ := fun ⟨e, a⟩ => (e.exists_comap f).imp fun _ h => by simp only [h, a, and_self]
      rk_eq {ι} _ _ _ := fun ⟨e, a⟩ => by
        have := same (1 : Mat ι ι) e 1 one_pos
        rw [test, test, Lin.Sub.map_one, Lin.Sub.map_one] at this; simpa [a, len_lat_ball] using this }
    (by rintro ι _ g _ _ f ⟨e, rfl, rfl⟩
        exact ⟨⟨e.α, fun j => ((e.g j).1, ⟨g * (e.g j).2.1, fun s m => by simp [(e.g j).2.2 s m, f s m]⟩), e.K, e.const⟩,
          by simp [Expr.eval, fix e.const, A, perm_mul]⟩)
    fun _ _ _ _ f _ _ ⟨e, a, b⟩ => a ▸ b ▸ same f e
  exact ⟨F, φ, fun g => r ((Expr.exists_gen _ _ (g, ⟨1, fun _ _ => rfl⟩)).imp fun _ h => by simp [h, A, perm_one]) (o g x)⟩

end RankTwoForms.Integers.Gauss
