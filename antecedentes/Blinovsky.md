# Qué implica el lema 1 de Blinovsky y dónde se necesita una justificación

**Lectura del 14 de diciembre de 2026.** La [primera versión del preprint](https://arxiv.org/pdf/1402.1505v1#page=2) de Vladimir Blinovsky ya contiene la fórmula del lema 1, con fecha 6 de febrero de 2014. La [cuarta versión](https://arxiv.org/pdf/1402.1505v4) es del 14 de junio de 2025. El método cambia entre versiones. Esta nota analiza expresamente la cuarta, sin inferir de los fallos de un argumento que la fórmula sea falsa ni que no pueda probarse de otro modo.

## Por qué importa para nosotros

En ese manuscrito ℓ es el número de miembros disjuntos prohibidos y k el tamaño de cada grupo. Para (ℓ,n,k) = (4,25,6), la fórmula del lema 1 implica que basta maximizar sobre los seis enteros de la tabla. El candidato i es el número de grupos con al menos i puntos entre los primeros 4i−1.

| i | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Tamaño | 102.487 | 98.560 | 97.020 | 96.460 | 96.900 | 100.947 |

Para (ℓ,n,k) = (4,29,7), la misma cuenta da 902.980, 867.945, 853.512, 846.638, 844.968, 850.839 y 888.030. El mayor es 902.980. Esta segunda lista se calcula en blinovsky.py. La comprobación de la implicación en Precedente.lean corresponde a la primera tabla.

Por tanto, los **valores** estaban incluidos en una afirmación previa de alcance mayor. La fórmula predicha ya estaba en la conjetura de 1965. Lo que hay que evaluar es la prueba. En la carpeta del caso de cuatro, formal/Precedente.lean verifica la implicación numérica y los dos cálculos finitos de las secciones siguientes. El archivo importa Cierre.lean. La demostración del máximo se hace antes e independientemente del preprint.

## Un signo en la página 10

Numeramos aquí los puntos de 1 a 25. En (18) se exige que el peso sea estrictamente mayor que δ. Para a = 7 la sucesión vale 1/7 en los primeros siete puntos y cero en los demás. En los cuatro grupos disjuntos de la página 10, formados por clases de residuos módulo 4 entre 1 y 24, los pesos son 2/7, 2/7, 2/7 y 1/7. Si se toma δ < ψ = 1/7 como indica el texto, entran los cuatro. Esto también falla para un δ arbitrariamente próximo a ψ por debajo. Cambiar a δ ≥ ψ, por ejemplo δ = ψ, corrige este cálculo local.

## El paso a restricciones sobre un solo prefijo

En la página 4 se adopta una representación mediante una desigualdad para el caso extremo. El paso a las funciones de un solo escalón de las páginas 9–10 necesitaría una demostración que conserve tanto la optimalidad como la condición de emparejamiento.

El desplazamiento por sí solo no da esa reducción. Consideremos una familia desplazada que contiene todos los grupos que tocan {1,2}, el grupo excepcional E = {4,5,6,7,8,9} y todos los grupos que contienen 3 y tocan E. No admite cuatro disjuntos, pues, fuera de los que tocan {1,2}, dos miembros siempre se cortan. Es desplazada porque adelantar un punto de E lleva al grupo excepcional o introduce un centro, y adelantar un punto de un grupo con 3 conserva su intersección con E o introduce uno de los dos primeros puntos.

La familia contiene E y A = {2,21,22,23,24,25}, y excluye X = {4,8,12,16,20,24}. Para cualquier longitud a, el menor de los números de elementos de E y A en el prefijo es como máximo el de X. Para a < 4 sirve E. Desde 4 sirve A. Toda condición de un solo escalón que admita E y A admite también X. Lo mismo vale para una intersección de tales condiciones. El ejemplo se refiere a familias desplazadas admisibles en general. No contradice la existencia de un máximo ordinario de un solo escalón.

## Un límite del argumento analítico

En las páginas 6–7, el factor A del producto gaussiano omite la desigualdad cuya derivada se estudia. Se usa que σᵢ² log A tiende a cero. Esto necesita condiciones adicionales si hay varias desigualdades. Considérense dos funciones de pesos constantes en los tres y en los siete primeros lugares respectivamente, normalizadas para que sumen uno. Tomemos ambos umbrales iguales a 1/5. Las dos restricciones son activas. La familia resultante consta de los grupos que tocan los tres primeros puntos y tienen al menos dos entre los siete primeros. No tiene cuatro disjuntos. Los vectores satisfacen incluso la normalización de (4) tras restar δ/6 a cada coordenada y dividir por 1−25δ/6, que es positivo.

* Para V = {1,8,12,16,20,24}, al omitir la primera restricción queda un margen negativo de −2/35 en la segunda. El punto 1 pertenece a V y el 3 no pertenece.
* Para W = {4,5,12,16,20,24}, al omitir la segunda queda un margen negativo de −1/5 en la primera. El punto 4 pertenece a W y el 7 no pertenece.

Si Φ es la función de distribución normal, Φ(−t) ≤ exp(−t²/2) para t ≥ 0, por la desigualdad de Markov aplicada a exp(−tZ) con Z normal estándar. En el primer caso, para que σ₁² log A tienda a cero hace falta σ₁/σ₂ → 0. En el segundo se necesitaría σ₂/σ₁ → 0. No se pueden cumplir las dos cosas. Factores constantes de normalización no alteran el límite. El mismo obstáculo persiste si los umbrales tienden a 1/5 porque los márgenes negativos son estrictos.

Esto cuestiona la afirmación de límite para sistemas generales de restricciones. Cuando solo existe una, el producto vacío no ofrece ese obstáculo. En ese caso vuelve a necesitarse la justificación de la reducción a una desigualdad y del paso a pesos de un único escalón. Una igualdad entre sumas de exponenciales en un punto crítico tampoco da automáticamente la igualdad término a término de (12) si se permiten parámetros dependientes del suavizado.

## Conclusión prudente

No hemos podido validar el argumento de la cuarta versión como demostración de la cota. Tampoco se ha establecido una refutación del lema ni un dictamen sobre todas las versiones. Para citar el resultado propio conviene hablar de **pruebas en Lean para grupos de seis y de siete con cuatro grupos disjuntos prohibidos**, mencionar la afirmación previa y mantener abierta la cuestión de prioridad. El lema 1, por sí mismo, no clasifica los casos de igualdad ni da las constantes de estabilidad ni los máximos con cubierta restringida.

Para repetir la parte numérica, ejecutar python3 blinovsky.py y comparar con blinovsky.txt. La observación sobre el límite es un argumento escrito. La parte de Lean incluye las cuentas deterministas y no la discusión analítica.
